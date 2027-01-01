"""First-slice differential type check of canonical E against a Slang point.

From the repo root, after building LeanModels.Sv.Ingest2:
  python3 harness/sv/point_types.py --top dut --point N=6,EN=1 dut.sv
  python3 harness/sv/point_types.py --public
Stdout is JSON Lines, one issue per occurrence. Exit 1 for mismatches,
2 for incomplete-only runs, 0 for a nonempty clean comparison.
The harness reads no resolved values from a second extracted envelope.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

import pyslang as p
from pyslang import ast as a

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'extractors/sv'))
import extract as sv

QUERIES = {'$bits', '$size', '$left', '$right', '$high', '$low',
           '$increment', '$dimensions', '$unpacked_dimensions'}


def integer(cv):
    if cv is not None and not cv.hasUnknown() and isinstance(cv.value, p.SVInt):
        return int(cv.value)
    return None


def scalar(t):
    dims = []
    part = t.canonicalType
    while isinstance(part, (a.PackedArrayType, a.EnumType)):
        if isinstance(part, a.EnumType):
            part = part.baseType.canonicalType
        else:
            dims.append([part.range.left, part.range.right])
            part = part.elementType.canonicalType
    # A packed record contributes its own innermost range, including
    # when it is the element of an array. A scalar bit does not.
    if part.isPredefinedInteger or isinstance(part, (a.PackedStructType, a.PackedUnionType)):
        dims.append([part.fixedRange.left, part.fixedRange.right])
    return dict(width=t.bitWidth, signed=t.isSigned, two=not t.isFourState, dims=dims)


def aggregate(t):
    t = t.canonicalType
    if isinstance(t, (a.PackedArrayType, a.FixedSizeUnpackedArrayType)):
        if t.elementType.canonicalType.isStruct or t.isUnpackedArray:
            return dict(range=[t.range.left, t.range.right], elem=aggregate(t.elementType))
    if t.isStruct:
        return dict(fields=[[f.name, aggregate(f.type)] for f in t if isinstance(f, a.FieldSymbol)])
    return scalar(t)


def project(comp, sm, top):
    """Observe the point compilation before any specialization deduplication."""
    roots = list(comp.getRoot().topInstances)
    if len(roots) != 1 or roots[0].name != top or any(d.isError() for d in comp.getAllDiagnostics()):
        raise ValueError('missing or ambiguous root, or Slang diagnostics')
    rows = []
    seen = set()
    required = []

    def name(sym):
        path = sym.hierarchicalPath
        if not path.startswith(top + '.'):
            raise ValueError('nonlocal symbol ' + path)
        return path[len(top) + 1:]

    def location(node):
        pos = node.location if isinstance(node, a.Symbol) else node.sourceRange.start
        loc = sm.getFullyExpandedLoc(pos)
        at = f'{sm.getFileName(loc)}:{sm.getLineNumber(loc)}:{sm.getColumnNumber(loc)}'
        if sm.isMacroLoc(pos):
            origin = sm.getFullyOriginalLoc(pos)
            at += f'@{sm.getFileName(origin)}:{sm.getLineNumber(origin)}:{sm.getColumnNumber(origin)}'
        return at

    def add(node, role, key, value):
        rows.append((location(node), role, key, value))

    def packed_fields(t, path):
        # Scalar storage retains packed dimensions but no field table.
        # Preserve member occurrences separately from the shape comparison.
        t = t.canonicalType
        while isinstance(t, a.PackedArrayType):
            t = t.elementType.canonicalType
        if isinstance(t, (a.PackedStructType, a.PackedUnionType)):
            for f in t:
                if isinstance(f, a.FieldSymbol):
                    key = path + '.' + f.name
                    add(f, 'field', key, dict(offset=f.bitOffset, **scalar(f.type)))
                    packed_fields(f.type, key)

    def offset(x):
        # The result range of a dynamic indexed part select describes
        # its width, not the selected labels in the source.
        if isinstance(x, a.ElementSelectExpression):
            label = integer(x.selector.constant)
        elif integer(x.left.constant) is not None and integer(x.right.constant) is not None:
            label = x.type.fixedRange.right
        else:
            return None
        base = x.value.type.fixedRange
        if label is None or not base.containsPoint(label):
            return None
        stride = x.value.type.bitWidth // base.width
        lo = base.translateIndex(label) * stride
        if lo + x.type.bitWidth > x.value.type.bitWidth:
            return None
        return lo

    def window(x):
        # Each packed selection addresses its immediate base. Translate
        # within that dimension before combining offsets (§§7.4, 11.5.1).
        width, lo = x.type.bitWidth, 0
        while (isinstance(x, (a.ElementSelectExpression, a.RangeSelectExpression))
               and x.value.type.isIntegral):
            step = offset(x)
            lo = None if lo is None or step is None else lo + step
            x = x.value
        if isinstance(x, a.NamedValueExpression):
            signal = name(x.symbol)
        elif (isinstance(x, a.ElementSelectExpression)
              and isinstance(x.value, a.NamedValueExpression)
              and isinstance(x.value.type.canonicalType, a.FixedSizeUnpackedArrayType)):
            # A flattened cell is identified only by its bound symbol and
            # constant label. Never parse flattened names or SV text.
            index = integer(x.selector.constant)
            if index is None or not x.value.type.fixedRange.containsPoint(index):
                return None, None
            signal = f'{name(x.value.symbol)}[{index}]'
        else:
            return None, None
        return signal, None if lo is None else [lo, width]

    def operand(x):
        if isinstance(x, a.NamedValueExpression):
            return ['id', name(x.symbol)]
        if isinstance(x, a.ConcatenationExpression):
            parts = [operand(part) for part in x.operands]
            return ['concat', parts] if None not in parts else None
        if isinstance(x, a.IntegerLiteral):
            return ['lit', ''.join(str(x.value[i]) for i in reversed(range(x.type.bitWidth)))]
        return None

    def expression(dst, x, port=False):
        if x is None:
            return
        # A conversion chain belongs to the source edge, including the implicit
        # port or assignment context. Do not normalize before recording it.
        context = x
        conversions = []
        while isinstance(x, a.ConversionExpression):
            conversions.append(x)
            x = x.operand
        casts = [c for c in conversions if not c.isImplicit]
        if casts:
            seen.update(casts)
            chain = [dict(implicit=c.isImplicit, **scalar(c.type)) for c in reversed(conversions)]
            add(casts[0], 'cast', dst, dict(operand=scalar(x.type), stages=chain,
                source=operand(x)))
        if isinstance(x, a.CallExpression) and x.subroutineName in QUERIES:
            seen.add(x)
            add(x, 'query', dst, dict(query=x.subroutineName, result=integer(x.constant),
                                     operand=scalar(x.arguments[0].type)))
        elif port and not casts:
            value = integer(context.constant)
            if value is not None:
                add(context, 'port-value', dst, dict(value=value, width=context.type.bitWidth))
            elif isinstance(x, a.NamedValueExpression):
                role = 'array-input' if x.type.isUnpackedArray else 'connection'
                add(x, role, dst, name(x.symbol))
            elif not isinstance(x, (a.ElementSelectExpression, a.RangeSelectExpression)):
                add(x, 'hole', dst, 'input expression')
        if isinstance(x, a.UnaryExpression):
            x = x.operand
        if isinstance(x, (a.ElementSelectExpression, a.RangeSelectExpression)):
            if not x.value.type.isIntegral:
                if port:
                    add(x, 'hole', dst, 'unpacked input selection')
                return
            signal, interval = window(x)
            if signal is None:
                add(x, 'hole', dst, 'selection base')
            elif interval is None:
                add(x, 'hole', dst, 'unresolved selection')
            else:
                add(x, 'select', dst, interval + [signal])

    def constant(q):
        if not isinstance(q, a.ParameterSymbol) or not q.type.isIntegral:
            return None
        return dict(value=integer(q.value), type=[q.type.bitWidth, q.type.isSigned])

    def target(x, port=None):
        if not isinstance(x, (a.ElementSelectExpression, a.RangeSelectExpression)):
            return False
        if (isinstance(x, a.ElementSelectExpression)
                and isinstance(x.value, a.NamedValueExpression)
                and isinstance(x.value.type.canonicalType, a.FixedSizeUnpackedArrayType)
                and x.type.isIntegral):
            key = name(x.value.symbol)
            label = integer(x.selector.constant)
            if label is None or not x.value.type.fixedRange.containsPoint(label):
                add(x, 'hole', key, 'unresolved unpacked target')
                return False
            add(x, 'cell', key, [label, [x.type.bitWidth, port]])
            return True
        if not x.value.type.isIntegral:
            add(x, 'hole', port or 'selection base', 'unsupported unpacked target')
            return False
        signal, interval = window(x)
        if interval is None:
            add(x, 'hole', signal or 'selection base', 'unresolved target')
        else:
            add(x, 'target', signal, interval)
        return False

    def visit(n):
        if isinstance(n, a.GenerateBlockSymbol) and n.isUninstantiated:
            return a.VisitAction.Skip
        if isinstance(n, a.ContinuousAssignSymbol) and isinstance(n.assignment, a.AssignmentExpression):
            target(n.assignment.left)
        if isinstance(n, a.InstanceSymbol) and n != roots[0]:
            path = name(n) + '.'
            values = []
            for q in n.body.parameters:
                if not q.isLocalParam:
                    v = constant(q)
                    values.append([q.name, v])
                    if isinstance(q, a.ParameterSymbol):
                        expr = q.initializer
                        while isinstance(expr, a.ConversionExpression) and expr.isImplicit:
                            expr = expr.operand
                        if isinstance(expr, a.CallExpression) and expr.subroutineName in QUERIES:
                            seen.add(expr)
            add(n, 'child', path, [n.definition.name, values])
            for q in n.portConnections:
                x = q.expression
                dst = path + q.port.name
                if x is None:
                    add(n, 'hole', dst, 'open port')
                elif q.port.direction == a.ArgumentDirection.In:
                    expression(dst, x, True)
                elif isinstance(x, a.AssignmentExpression) and isinstance(x.left, a.NamedValueExpression):
                    add(x.left, 'connection', name(x.left.symbol), dst)
                elif (isinstance(x, a.AssignmentExpression) and
                      isinstance(x.left, (a.ElementSelectExpression, a.RangeSelectExpression))):
                    if not target(x.left, dst):
                        add(n, 'hole', dst, 'selected output port')
                else:
                    add(n, 'hole', dst, 'unsupported port connection')
        if isinstance(n, (a.NetSymbol, a.VariableSymbol)):
            if n.parentScope.isProceduralContext:
                add(n, 'local', name(n), scalar(n.type))
                return
            t = n.type.canonicalType
            dims = []
            while isinstance(t, a.FixedSizeUnpackedArrayType):
                dims.append([t.range.left, t.range.right])
                t = t.elementType.canonicalType
            if t.isUnpackedStruct or (dims and t.isStruct):
                add(n, 'aggregate', name(n), aggregate(n.type))
            elif dims:
                add(n, 'memory', name(n), [scalar(t), dims])
                packed_fields(t, name(n))
            elif t.isIntegral:
                add(n, 'decl', name(n), scalar(t))
                packed_fields(t, name(n))
            else:
                add(n, 'hole', name(n), str(t.kind))
            if isinstance(n, a.NetSymbol) and n.netType.netKind in (a.NetType.Supply0, a.NetType.Supply1):
                add(n, 'supply', name(n), dict(width=t.bitWidth, bit=int(n.netType.netKind == a.NetType.Supply1)))
        if isinstance(n, a.ParameterSymbol) and n.isLocalParam and n.initializer is not None:
            x = n.initializer
            while isinstance(x, a.ConversionExpression) and x.isImplicit:
                x = x.operand
            if isinstance(x, a.CallExpression) and x.subroutineName in QUERIES:
                seen.add(x)
                add(x, 'constant', name(n), constant(n))
        if (isinstance(n, a.AssignmentExpression) and isinstance(n.left, a.NamedValueExpression)
                and not isinstance(n.right, a.EmptyArgumentExpression)):
            expression(name(n.left.symbol), n.right)
        if ((isinstance(n, a.ConversionExpression) and not n.isImplicit) or
                (isinstance(n, a.CallExpression) and n.subroutineName in QUERIES)):
            required.append(n)

    roots[0].visit(visit)
    for n in required:
        if n not in seen:
            add(n, 'hole', 'unmapped expression', str(n.kind))
    return rows


def indexed(rows):
    groups = defaultdict(list)
    for key, val in rows:
        groups[key].append(val)
    return groups


def conversion_check(spec, expr, explicit):
    """Compare operand-outwards. A sign change can be visible only at extension."""
    stages = []
    while expr and expr[0] in ('signed', 'resize', 'squash'):
        stages.append(expr[:-1])
        expr = expr[-1]
    if not spec['source'] or expr != spec['source']:
        return 'incomplete'
    widths = []
    w = spec['operand']['width']
    for step in reversed(stages):
        if step[0] == 'squash':
            widths.append(['squash'])
        elif step[1] != w:
            widths.append(['signed' if step[1] > w and step[0] == 'signed' else 'resize', step[1]])
            w = step[1]
    need = []
    prev = spec['operand']
    for step in spec['stages']:
        if prev['width'] != step['width']:
            sign = step['width'] > prev['width'] and prev['signed']
            need.append(['signed' if sign else 'resize', step['width']])
        if not prev['two'] and step['two']:
            need.append(['squash'])
        prev = step
    if need != widths:
        return 'mismatch'
    # Identity or signing-only casts can be erased. The assignment cache
    # cannot establish their provenance or how many such casts survived.
    if not explicit or sum(not s['implicit'] for s in spec['stages']) != 1:
        return 'incomplete'
    return None


def constant_check(role, want, expr):
    """Compare only literals whose whole conversion chain preserves the bits."""
    widths = []
    while expr and expr[0] in ('resize', 'signed', 'squash'):
        if expr[0] != 'squash':
            widths.append(expr[1])
        expr = expr[-1]
    if not expr or expr[0] != 'lit' or not expr[1] or set(expr[1]) - {'0', '1'}:
        return 'incomplete'
    # Squashing a known literal and resizing to its own width are identities.
    # A later resize can hide an earlier truncation (§§6.11, 11.8).
    width = len(expr[1])
    if any(w != width for w in widths):
        return 'incomplete'
    if role == 'port-value':
        if width != want['width']:
            return 'incomplete'
        value = want['value']
    else:
        if width < 32 or want['result'] is None:
            return 'incomplete'
        value = want['result']
    return None if int(expr[1], 2) == value % (1 << width) else 'mismatch'


def edge_check(role, want, edge):
    expr, explicit = edge
    if not expr or expr[0] == 'hole':
        return 'incomplete'
    if role == 'cast':
        return conversion_check(want, expr, explicit)
    if role in ('port-value', 'query'):
        return constant_check(role, want, expr)
    if role == 'array-input':
        if expr[0] != 'memory':
            return 'incomplete'
        return None if expr[1] == want else 'mismatch'
    while expr[0] in ('resize', 'signed', 'squash'):
        expr = expr[-1]
    if role == 'connection':
        return None if expr == ['id', want] else 'incomplete'
    if expr[0] == 'unary':
        expr = expr[1]
    if expr[0] != 'slice' or expr[3] != ['id', want[2]]:
        return 'incomplete'
    return None if expr[1:3] == want[:2] else 'mismatch'


def join(top, source, rows, loaded):
    """Produce issues only. Never let a missing, duplicated or ambiguous key pass."""
    if loaded.get('top') != top or not rows:
        yield 'incomplete', source, 'root', top, top, loaded.get('error', 'empty or different root')
        return
    decls = indexed(loaded['decls'])
    children = loaded['children']
    tables = {'decl': decls, 'supply': decls, 'memory': indexed(loaded['mems']),
              'aggregate': indexed(loaded['aggs']), 'local': indexed(loaded['locals']),
              'constant': indexed(loaded['constants']),
              'child': indexed((x['path'], [x['module'], x['values']]) for x in children)
                       if isinstance(children, list) else {}}
    if isinstance(children, str):
        yield 'incomplete', source, 'hierarchy', top, None, children
    edges = indexed(loaded['assigns'])
    counts = Counter((role, key) for _, role, key, _ in rows)
    windows = indexed(loaded['windows'])
    cells = indexed(loaded['cells'])
    cell_counts = Counter((key, v[0]) for _, r, key, v in rows if r == 'cell')
    target_counts = Counter((key, tuple(w)) for _, r, key, w in rows if r == 'target')
    for at, role, key, want in rows:
        if role == 'cell':
            values = cells.get(key, [])
            label, (width, port) = want
            # Match repeated writes by their unique labels only. The order
            # of generated processes is not an occurrence identifier.
            matches = [v for v in values if v[0] == label]
            if counts[role, key] == len(values) == 1 and values[0][0] is not None:
                matches = values
            if len(matches) != 1 or cell_counts[key, label] != 1:
                yield 'incomplete', at, role, key, want, values
                continue
            actual, (bits, src) = matches[0]
            if actual != label or bits != width:
                yield 'mismatch', at, role, key, want, matches[0]
            elif port is not None and src != port:
                yield 'incomplete' if src is None else 'mismatch', at, role, key, want, matches[0]
            continue
        if role == 'field':
            yield 'incomplete', at, role, key, want, None
            continue
        if role == 'target':
            values = windows.get(key, [])
            if counts[role, key] == len(values) == 1:
                if values[0] != want:
                    yield 'mismatch', at, role, key, want, values[0]
            elif values.count(want) != 1 or target_counts[key, tuple(want)] != 1:
                yield 'incomplete', at, role, key, want, values
            continue
        values = tables.get(role, edges).get(key, [])
        if role == 'hole' or len(values) != 1 or counts[role, key] != 1:
            yield 'incomplete', at, role, key, want, values
            continue
        got = values[0]
        if role in ('query', 'connection', 'array-input', 'cast', 'select', 'port-value'):
            status = edge_check(role, want, got)
        elif role == 'local':
            status = 'mismatch' if want['width'] != got else 'incomplete'
        elif role == 'supply':
            got = got[1]
            status = ('incomplete' if got is None else None if
                      got == str(want['bit']) * want['width'] else 'mismatch')
        elif role == 'constant':
            status = ('incomplete' if not want or any(None in v.values() for v in (want, got))
                      else 'mismatch' if want != got else None)
        elif role == 'child':
            status = ('incomplete' if any(not v or None in v.values() for _, v in want[1] + got[1]) else
                      'mismatch' if want != got else None)
        elif role == 'aggregate':
            status = aggregate_check(want, got)
        else:
            if role == 'decl':
                got = got[0]
            status = shape_check(want, got) if role == 'decl' else (
                'mismatch' if want[1] != got[1] else shape_check(want[0], got[0]))
        if status:
            yield status, at, role, key, want, got
    for key, group in windows.items():
        if len(group) > counts['target', key]:
            yield 'incomplete', source, 'target', key, None, group
    for key, group in cells.items():
        if len(group) > counts['cell', key]:
            yield 'incomplete', source, 'cell', key, None, group
    for role, table in tables.items():
        if role in ('supply', 'constant'):
            continue
        for key in table:
            if not counts[role, key] and not (role == 'decl' and counts['local', key]):
                yield 'incomplete', source, role, key, None, table[key]


def shape_check(want, got):
    if any(want[k] != got[k] for k in ('width', 'signed', 'two')):
        return 'mismatch'
    if got['dims'] is None:
        return 'incomplete' if want['dims'] else None
    return 'mismatch' if got['dims'] != want['dims'] else None


def aggregate_check(want, got):
    if 'fields' in want and 'fields' in got:
        if [k for k, _ in want['fields']] != [k for k, _ in got['fields']]:
            return 'mismatch'
        results = [aggregate_check(x[1], y[1]) for x, y in zip(want['fields'], got['fields'])]
        return 'mismatch' if 'mismatch' in results else 'incomplete' if 'incomplete' in results else None
    if 'range' in want and 'range' in got:
        if want['range'] != got['range']:
            return 'mismatch'
        return aggregate_check(want['elem'], got['elem'])
    if 'width' in want and 'width' in got:
        return shape_check(want, got)
    return 'incomplete'


def compile_point(top, sources, includes, defines, params):
    """Same point compilation as write_probe_sidecar, with a fresh source manager."""
    sm = p.SourceManager()
    pp = p.parsing.PreprocessorOptions()
    pp.additionalIncludePaths = includes
    pp.predefines = defines
    tree = p.syntax.SyntaxTree.fromFiles(sources, sm, p.Bag([pp]))
    old = sv._SYM_PARAM_OVERRIDES
    try:
        sv._SYM_PARAM_OVERRIDES = sv._probe_overrides(params.items())
        comp = sv._sym_top_compilation(top)
        comp.addSyntaxTree(tree)
    finally:
        sv._SYM_PARAM_OVERRIDES = old
    return comp, sm


def identity(sm, sources, includes, defines):
    # All buffers belong to this fresh compilation. Include macro bodies and
    # arguments in source-manager order, not just the top-level file names.
    h = hashlib.sha256(json.dumps([sources, includes, defines]).encode())
    for b in sm.getAllBuffers():
        kind = sm.getBufferKind(b)
        body = sm.getSourceText(b).removesuffix('\0').encode()
        path = ''
        if kind in (p.BufferKind.DesignFile, p.BufferKind.IncludeFile, p.BufferKind.LibraryFile):
            path = str(sm.getFullPath(b))
            if not path.startswith('<unnamed_buffer') and Path(path).read_bytes() != body:
                raise ValueError(f'changed source {path}')
        h.update(json.dumps([path, str(kind), hashlib.sha256(body).hexdigest()]).encode())
    return h.hexdigest()


def public_cases(manifest):
    """Default point of each public symbolic envelope and distinct cases2 points."""
    cases = json.loads((ROOT / 'harness/sv/cases2.json').read_text())['cases']
    examples = ROOT / 'Examples/system-verilog'
    points = defaultdict(list)
    for c in cases:
        key = (c['example'], c['top'])
        params = c.get('params') or {}
        if params and params not in points[key]:
            points[key].append(params)
    for line in manifest:
        path = Path(line.strip())
        env = json.loads(path.read_text())
        if env.get('schema_version') != 'sv-0.2' or env.get('mode') != 'symbolic':
            continue
        top = env['top']
        sources = [v if isinstance(v, str) else v['path'] for v in env['source_files']]
        key = (str(path.resolve().parent.relative_to(examples)), top)
        for params in [{}] + points[key]:
            yield dict(top=top, sources=sources, params=params,
                       retain=env.get('retain_proc_rewrites', False), envelope=str(path))


def hoisted(rows, envelope, sm):
    # Hoisted names are extractor-generated. Join only by an unambiguous
    # declaration span in a single file with no macro expansions or includes.
    files = [b for b in sm.getAllBuffers() if not str(sm.getFullPath(b)).startswith('<unnamed_buffer')]
    if len(files) != 1 or sm.getBufferKind(files[0]) != p.BufferKind.DesignFile:
        return rows
    module = envelope['design']['modules'][0]
    by_span = defaultdict(list)
    for d in module.get('decls', []):
        if d.get('hoisted_local') and d.get('span'):
            pos = d['span']
            by_span[f":{pos['line']}:{pos['col']}"].append(d['name'])
    result = []
    for at, role, key, shape in rows:
        if role == 'local' and '.' not in key:
            matched = [ns[0] for pos, ns in by_span.items() if at.endswith(pos) and len(ns) == 1]
            if len(matched) == 1:
                role, key = 'decl', matched[0]
        result.append((at, role, key, shape))
    return result


def run(cases):
    totals = Counter()
    runner = ['lake', 'env', 'lean', '--run', str(ROOT / 'harness/sv/point_types.lean')]
    with tempfile.TemporaryDirectory() as work, subprocess.Popen(
            runner, stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True) as proc:
        target = str(Path(work) / 'family.sv.json')
        for request, case in enumerate(cases):
            top, sources, params = case['top'], case['sources'], case['params']
            meta = dict(top=top, params=params, sources=sources, retain=case.get('retain', True))
            if 'envelope' in case:
                meta['envelope'] = case['envelope']
            try:
                includes = list(dict.fromkeys(case.get('includes', []) + [str(Path(f).parent) for f in sources]))
                defines = case.get('defines', [])
                comp, sm = compile_point(top, sources, includes, defines, params)
                rows = project(comp, sm, top)
                meta['identity'] = identity(sm, sources, includes, defines)
                sv.process_symbolic(top, sources, includes, target, defines=defines,
                                    retain_proc_rewrites=meta['retain'], allow_errors=False)
                if not meta['retain']:
                    rows = hoisted(rows, json.loads(Path(target).read_text()), sm)
                if identity(sm, sources, includes, defines) != meta['identity']:
                    raise ValueError('input changed during extraction')
                print(json.dumps(dict(request=request, file=target, params=params)), file=proc.stdin, flush=True)
                reply = proc.stdout.readline()
                if not reply:
                    raise RuntimeError('Lean observer stopped without a response')
                try:
                    record = json.loads(reply)
                except json.JSONDecodeError as err:
                    raise RuntimeError(f'unexpected Lean output {reply[:300]}') from err
                if record.get('request') != request:
                    raise RuntimeError(f'unmatched observation {reply[:300]}')
                issues = list(join(top, sources[0], rows, record['observation']))
            except (ValueError, KeyError, OSError, AttributeError, TypeError, sv.ExtractError) as err:
                if isinstance(err, BrokenPipeError):
                    raise
                issues = [('incomplete', sources[0], 'input', top, None, str(err))]
            totals['points'] += 1
            if not issues:
                totals['clean'] += 1
            for occurrence, (status, at, role, key, want, got) in enumerate(issues):
                totals[status] += 1
                print(json.dumps(dict(meta, status=status, at=at, role=role, key=key, issue=occurrence,
                                      slang=want, loaded=got), separators=(',', ':')), flush=True)
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError('Lean observer failed')
    print('point_types', p.__version__, dict(totals), file=sys.stderr)
    return 1 if totals['mismatch'] else 2 if totals['incomplete'] or not totals['points'] else 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument('--top')
    modes.add_argument('--public', action='store_true')
    modes.add_argument('--cases', type=Path, help='JSON Lines of top, sources, params, optional retain')
    parser.add_argument('--manifest', type=Path, help='list of public .sv.json files without git')
    parser.add_argument('--point', default='')
    parser.add_argument('--plain', action='store_true')
    parser.add_argument('-I', dest='includes', action='append', default=[])
    parser.add_argument('-D', dest='defines', action='append', default=[])
    parser.add_argument('sources', nargs='*')
    args = parser.parse_args()
    if args.public:
        files = args.manifest.read_text() if args.manifest else subprocess.check_output(
            ['git', 'ls-files', 'Examples/system-verilog/*.sv.json'], cwd=ROOT, text=True)
        return run(public_cases(files.splitlines()))
    if args.cases:
        return run(map(json.loads, args.cases.read_text().splitlines()))
    if not args.sources:
        parser.error('specify the sources for --top')
    points = sv.parse_probe_points(args.point) if args.point else [[]]
    return run(dict(top=args.top, sources=args.sources, params=dict(pt), retain=not args.plain,
                    includes=args.includes, defines=args.defines) for pt in points)


if __name__ == '__main__':
    sys.exit(main())
