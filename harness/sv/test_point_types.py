"""Run from the root with python3 harness/sv/test_point_types.py.
Add --live to exercise the Lean observer in a single batch as well.
"""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest

import point_types as pt

LIVE = '--live' in sys.argv
ARRAY_PORT = 'unpacked_port_parameterized_canonical_e'
ARRAY_SOURCE = f'Examples/system-verilog/sem2/{ARRAY_PORT}/{ARRAY_PORT}.sv'
if LIVE:
    sys.argv.remove('--live')

# Different declarations named word_t. The child uses the same parameter
# twice with distinct actuals. Comparing only a definition and K loses one.
CONTROL = """
module leaf #(parameter int K=4)(input logic [K-1:0] a, output logic [K-1:0] y);
  typedef logic [K-1:0] word_t;
  word_t z;
  assign z=a;
  assign y=z;
endmodule
module control #(parameter int N=4)
 (input logic [N-1:0] a,b, output logic [N-1:0] y,z);
  typedef logic [0:N-1] word_t;
  word_t tmp;
  assign tmp=a;
  leaf #(.K(N)) u(.a(tmp),.y(y)), v(.a(b),.y(z));
endmodule
"""
CAST = """
module cast_ok #(parameter int N=4)(input logic [7:0] a,output logic [7:0] y);
  assign y=3'(a);
endmodule
"""
FIXED = """
module fixed #(parameter int N=4)(input bit signed [4:2] a,output logic [31:0] y);
  typedef logic [2:0] word_t;
  assign y=$bits(word_t);
endmodule
"""

PACKED = """
module packed_control #(parameter int N=2)
    (input logic [1:0][N-1:0] a, output logic y);
  assign y=a[1][1];
endmodule
"""


def shape(width):
    return dict(width=width, signed=False, two=False, dims=[[width-1, 0]])


def observation():
    return dict(top='t', decls=[['a', [shape(8), None]]], assigns=[], locals=[],
                constants=[], mems=[], aggs=[], children=[], windows=[], cells=[])


class PointTypes(unittest.TestCase):
    def problems(self, rows, obs):
        return [(s, k) for s, _, k, *_ in pt.join('t', 't.sv', rows, obs)]

    def test_holes_and_multiplicity(self):
        row = ('t.sv:1:2', 'decl', 'a', shape(8))
        obs = observation()
        self.assertEqual(self.problems([row], obs), [])
        self.assertEqual(self.problems([], obs), [('incomplete', 'root')])
        self.assertEqual(len(self.problems([row, row], obs)), 2)
        obs['decls'] *= 2
        self.assertEqual(self.problems([row], obs), [('incomplete', 'decl')])
        obs['decls'] = []
        self.assertEqual(self.problems([row], obs), [('incomplete', 'decl')])
        self.assertEqual(self.problems([row], {'error': 'refused'}), [('incomplete', 'root')])

    def test_declaration_mutants(self):
        for change in (dict(dims=[[8, 1]]), dict(dims=[[0, 7]]), dict(signed=True),
                       dict(two=True), dict(width=3)):
            obs = observation()
            obs['decls'][0][1][0].update(change)
            rows = [('t.sv:1:1', 'decl', 'a', shape(8))]
            self.assertEqual(self.problems(rows, obs), [('mismatch', 'decl')])

    def test_explicit_cast_then_extension(self):
        spec = dict(source=['id', 'a'], operand=shape(8), stages=[
            dict(implicit=False, **shape(3)), dict(implicit=True, **shape(8))])
        good = ['resize', 8, ['resize', 3, ['id', 'a']]]
        self.assertIsNone(pt.conversion_check(spec, good, True))
        self.assertEqual(pt.conversion_check(spec, good, False), 'incomplete')
        self.assertEqual(pt.conversion_check(spec, ['resize', 8, ['id', 'a']], False), 'mismatch')
        self.assertEqual(pt.conversion_check(spec, ['resize', 8, ['id', 'b']], True), 'incomplete')

    def test_constant_conversions_preserve_high_bit(self):
        # A final resize to the expected width cannot recover a dropped bit.
        # In particular 4'b1000 narrowed to 3 bits and extended gives 0000.
        for width in range(2, 10):
            high = 1 << (width - 1)
            want = dict(width=width, value=high)
            literal = ['lit', '1' + '0' * (width - 1)]
            obs = observation()
            rows = [('dut:1', 'decl', 'a', shape(8)), ('dut:2', 'port-value', 'u.p', want)]
            for kind in ('resize', 'signed'):
                with self.subTest(width=width, kind=kind):
                    obs['assigns'] = [['u.p', [[kind, width, ['squash', literal]], False]]]
                    self.assertEqual(self.problems(rows, obs), [])
                    cut = ['resize', width - 1, literal]
                    obs['assigns'] = [['u.p', [[kind, width, cut], False]]]
                    self.assertEqual(self.problems(rows, obs), [('incomplete', 'port-value')])

    def test_query_conversion_chain(self):
        want = dict(query='$bits', result=8)
        literal = ['lit', format(8, '032b')]
        for kind in ('resize', 'signed'):
            self.assertIsNone(pt.edge_check('query', want, [[kind, 32, literal], False]))
            cut = [kind, 32, ['resize', 3, literal]]
            self.assertEqual(pt.edge_check('query', want, [cut, False]), 'incomplete')
        for source in (['lit', '0' * 31 + 'x'], ['lit', 'z' * 32], ['hole', 'lost']):
            self.assertEqual(pt.edge_check('query', want, [['squash', source], False]), 'incomplete')

    def test_nested_sign_change(self):
        spec = dict(source=['id', 'a'], operand=shape(2), stages=[
            dict(shape(2), signed=True, implicit=False),
            dict(shape(4), signed=True, implicit=False),
            dict(shape(8), signed=True, implicit=True)])
        self.assertEqual(pt.conversion_check(
            spec, ['signed', 8, ['resize', 4, ['id', 'a']]], True), 'mismatch')

    def test_wrong_value_observations(self):
        # Recorded kinds of discrepancy independent of whether the current
        # producer has since been repaired or refuses the source.
        rows = [('dut:1', 'decl', 'a', shape(8)),
                ('dut:2', 'supply', 'a', dict(width=8, bit=1)),
                ('dut:3', 'query', 'y', dict(query='$bits', result=6)),
                ('dut:4', 'child', 'u.', ['leaf', [['W', dict(type=[32, True], value=6)]]]),
                ('dut:5', 'select', 'z', [3, 2, 'a']),
                ('dut:6', 'port-value', 'u.b', dict(width=1, value=1))]
        obs = observation()
        obs['decls'][0][1][1] = '111'
        obs['assigns'] = [['y', [['lit', format(3, '032b')], False]],
                          ['z', [['slice', 4, 2, ['id', 'a']], False]],
                          ['u.b', [['lit', '0'], False]]]
        obs['children'] = [dict(module='leaf', path='u.',
                                values=[['W', dict(type=[32, True], value=3)]])]
        self.assertEqual(self.problems(rows, obs),
                         [('mismatch', r[1]) for r in rows[1:]])

    def test_missing_generated_windows(self):
        obs = observation()
        rows = [('dut:1', 'decl', 'a', shape(8))]
        rows.extend(('dut:2', 'target', 'a', [i, 1]) for i in range(4))
        self.assertEqual(self.problems(rows, obs), [('incomplete', 'target')] * 4)
        obs['windows'] = [['a', [i, 1]] for i in reversed(range(4))]
        self.assertEqual(self.problems(rows, obs), [])

    def test_whole_array_port(self):
        comp, sm = pt.compile_point(ARRAY_PORT, [ARRAY_SOURCE], [], [], {'W': 5, 'N': 3})
        rows = pt.project(comp, sm, ARRAY_PORT)
        self.assertEqual([(k, v) for _, role, k, v in rows if role == 'array-input'],
                         [('u.a', 'data')])
        self.assertEqual([(k, v) for _, role, k, v in rows if role == 'memory'],
                         [(k, [shape(5), [[0, 2]]]) for k in ('data', 'u.a')])
        for expr, status in [(['memory', 'data'], None), (['id', 'data'], 'incomplete'),
                             (['memory', 'other'], 'mismatch'), (None, 'incomplete')]:
            self.assertEqual(pt.edge_check('array-input', 'data', [expr, False]), status)

    def test_unpacked_cell_identity(self):
        source = 'Examples/system-verilog/loader_wall2/array_from_child_output.sv'
        top = Path(source).stem
        comp, sm = pt.compile_point(top, [source], [], [], {})
        rows = [r for r in pt.project(comp, sm, top) if r[1] == 'cell']
        cells = [['part', [i, [8, f'lanes[{i}].u.y']]] for i in range(2)]
        self.assertEqual([[k, v] for _, _, k, v in rows], cells)
        obs = observation()
        obs.update(decls=[], cells=cells[::-1])
        self.assertEqual(self.problems(rows, obs), [])
        for value, status in [([1, [1, 'lanes[1].u.y']], 'mismatch'),
                              ([1, [8, 'lanes[0].u.y']], 'mismatch'),
                              ([1, [8, None]], 'incomplete'),
                              ([None, [8, 'lanes[1].u.y']], 'incomplete')]:
            obs['cells'][0] = ['part', value]
            self.assertEqual(self.problems(rows, obs), [(status, 'cell')])
        obs['cells'] = cells[:1] * 2
        self.assertEqual(self.problems(rows, obs), [('incomplete', 'cell')] * 2)
        obs['cells'] = cells
        self.assertEqual(self.problems(rows[:1] * 2, obs), [('incomplete', 'cell')] * 2)
        self.assertEqual(self.problems(rows[:1], obs), [('incomplete', 'cell')])
        obs['cells'] = cells[1:]
        self.assertEqual(self.problems(rows[:1], obs), [('mismatch', 'cell')])

    def test_unpacked_targets_use_labels(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 't.sv'
            src.write_text("""module t(input logic [7:0] a);
              wire [7:0] x [-2:1], y [6:3];
              assign x[-1] = a;
              assign y[5] = a;
              assign x['x] = a;
              assign y[7] = a;
            endmodule""")
            comp, sm = pt.compile_point('t', [str(src)], [], [], {})
            rows = pt.project(comp, sm, 't')
            self.assertEqual([(k, v) for _, role, k, v in rows if role == 'cell'],
                             [('x', [-1, [8, None]]), ('y', [5, [8, None]])])
            self.assertEqual([k for _, r, k, _ in rows if r == 'hole'], ['x', 'y'])

    def test_aggregate(self):
        def record(hi):
            return dict(fields=[['items', dict(range=[hi, 0], elem=shape(4))]])
        self.assertEqual(pt.aggregate_check(record(0), record(1)), 'mismatch')
        missing = record(0)
        missing['fields'][0][1]['elem']['dims'] = None
        self.assertEqual(pt.aggregate_check(record(0), missing), 'incomplete')

    def test_packed_array_of_records(self):
        source = 'Examples/system-verilog/sem2/packed_struct_array_member_read_e/packed_struct_array_member_read_e.sv'
        top = Path(source).stem
        comp, sm = pt.compile_point(top, [source], [], [], {})
        rows = pt.project(comp, sm, top)
        shapes = {k: v for _, role, k, v in rows if role == 'decl'}
        self.assertEqual(shapes['tbl']['dims'], [[3, 0], [8, 0]])
        self.assertEqual(shapes['o_ent']['dims'], [[8, 0]])
        fields = [r for r in rows if r[1] == 'field']
        self.assertEqual([(k, v['offset']) for _, _, k, v in fields],
                         [('tbl.v', 8), ('tbl.base', 0), ('o_ent.v', 8), ('o_ent.base', 0)])
        obs = observation()
        obs['decls'] = [[k, [v, None]] for k, v in shapes.items()]
        # tbl[idx] is an additional unresolved selection.
        self.assertEqual(self.problems(rows, obs), [('incomplete', 'field')] * 4
                         + [('incomplete', 'hole')])

    def test_dynamic_index_is_not_a_fixed_label(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 't.sv'
            src.write_text("""module t(input logic [7:0] a, input logic [2:0] i,
                             output logic [1:0] y, output wire [7:0] z);
                               assign y = a[i +: 2];
                               assign z[3 +: 2] = y;
                             endmodule""")
            comp, sm = pt.compile_point('t', [str(src)], [], [], {})
            rows = pt.project(comp, sm, 't')
            self.assertEqual([(role, key) for _, role, key, _ in rows if role != 'decl'],
                             [('hole', 'y'), ('target', 'z')])
            self.assertEqual(next(v for _, r, _, v in rows if r == 'target'), [3, 2])

    def test_equal_width_shifted_range(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 't.sv'
            src.write_text("""module t #(parameter int P=2147483647) ();
              logic [((P+1) >>> 28)+10:((P+1) >>> 28)+9] a;
            endmodule""")
            comp, sm = pt.compile_point('t', [str(src)], [], [], {'P': 2147483647})
            rows = pt.project(comp, sm, 't')
            self.assertEqual(rows[0][3], dict(shape(2), dims=[[2, 1]]))
            obs = observation()
            obs['decls'][0][1][0] = dict(shape(2), dims=[[18, 17]])
            self.assertEqual(self.problems(rows, obs), [('mismatch', 'decl')])

    def test_nested_packed_windows(self):
        with tempfile.TemporaryDirectory() as d:
            src = Path(d) / 't.sv'
            src.write_text("""module t(input logic [0:1][5:2] a, input logic i,
                              output wire [1:0][3:0] z, output wire [1:0] y,
                              output wire b, c);
              assign y = a[0][4:3];
              assign z[1][1 +: 2] = y;
              assign b = a[i][2];
              assign c = a[1][6];
            endmodule""")
            comp, sm = pt.compile_point('t', [str(src)], [], [], {})
            rows = pt.project(comp, sm, 't')
            self.assertIn(('select', 'y', [5, 2, 'a']), [r[1:] for r in rows])
            self.assertIn(('target', 'z', [5, 2]), [r[1:] for r in rows])
            self.assertEqual([k for _, r, k, _ in rows if r == 'hole'], ['b', 'c'])

    def test_include_refresh(self):
        with tempfile.TemporaryDirectory() as d:
            header = Path(d) / 'width.svh'
            source = Path(d) / 't.sv'
            source.write_text('`include "width.svh"\nmodule t(output logic [`W-1:0] a); endmodule\n')
            ids = []
            for n in (3, 5):
                header.write_text(f'`define W {n}\n')
                c, sm = pt.compile_point('t', [str(source)], [d], [], {})
                rows = pt.project(c, sm, 't')
                self.assertEqual(rows[0][3]['width'], n)
                ids.append(pt.identity(sm, [str(source)], [d], []))
            self.assertNotEqual(*ids)

    def test_children(self):
        with tempfile.TemporaryDirectory() as d:
            source = Path(d) / 'test.sv'
            source.write_text(CONTROL)
            c, sm = pt.compile_point('control', [str(source)], [d], [], {'N': 2})
            rows = pt.project(c, sm, 'control')
            ports = [(k, v) for _, role, k, v in rows if role == 'connection']
            self.assertIn(('u.a', 'tmp'), ports)
            self.assertIn(('v.a', 'b'), ports)
            self.assertEqual([k for _, r, k, _ in rows if r == 'child'], ['u.', 'v.'])

    @unittest.skipUnless(LIVE, 'requires Lean runner')
    def test_live(self):
        with tempfile.TemporaryDirectory() as d:
            cases = []
            for name, text in [('cast_ok', CAST), ('fixed', FIXED), ('control', CONTROL),
                               ('packed_control', PACKED)]:
                src = Path(d) / (name + '.sv')
                src.write_text(text)
                cases.append(dict(top=name, sources=[str(src)], params={'N': 2}))
            for path in ('comb_mem/neg/cell_genvar', 'comb_mem/neg/unpacked_generate_array',
                         'cores/picorv32/walls/xz_memory', 'loader_wall2/array_from_child_output'):
                src = Path('Examples/system-verilog') / (path + '.sv')
                cases.append(dict(top=src.stem, sources=[str(src)], params={}, retain=False))
            for params in ({}, {'W': 5, 'N': 3}):
                cases.append(dict(top=ARRAY_PORT, sources=[ARRAY_SOURCE], params=params, retain=False))
            out = io.StringIO()
            with contextlib.redirect_stdout(out):
                rc = pt.run(cases)
            self.assertEqual(out.getvalue(), '')
            self.assertEqual(rc, 0)


if __name__ == '__main__':
    unittest.main()
