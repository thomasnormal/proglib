import LeanModels.Sv.SemGeometry
import LeanModels.Sv.Ingest2

/-! Regression tests for scalar declaration geometry (IEEE 1800-2023 §§6.11,
7.4, 11.5.1 and 11.6–11.8). Exercise the loader's actual two-parameter
design and isolate individual binding and dimension cases on the AST. -/

namespace Examples.«system-verilog».comb_lin.geometry
open LeanModels.Sv

load_design_sv2 chain from "Examples/system-verilog/comb_lin/lin_chain.sv.json"

-- Exercise the generated family directly. Removing the loader guard
-- must break this test even if the standalone checker still works.
example (w p : Nat) : chain.sem w p =
    chain.pdesign.guardSem [] [w, p] (fun _ => chain.pdesign.instantiateGDAlias2 [w, p]) := rfl

#guard (chain.sem 5 11).firstLoud.isNone
#guard match (chain.sem 2147483647 3).firstLoud with
  | some ("Instantiate", msg) => msg.startsWith "int32 range:" && msg.contains "width"
  | _ => false

example (domain : Nat → Nat → Prop)
    (h : ∀ w p, domain w p → (chain.sem w p).firstLoud = none) :
    ∀ w p, domain w p → chain.pdesign.semGeometry [] [w, p] = .ok () := by
  intro w p hp
  exact PDesign.semGeometry_of_guardSem (h w p hp)

example (w p : Nat) (h : chain.pdesign.semGeometry [] [w, p] = .ok ()) :
    chain.sem w p = chain.pdesign.instantiateGDAlias2 [w, p] :=
  PDesign.guardSem_of_ok h (fun _ => chain.pdesign.instantiateGDAlias2 [w, p])

private def input : PDesign :=
  { name := "unit"
    params := [{ name := "P", default? := some (.int 4), type? := some (.packed [⟨.int 31, .int 0⟩] (some 32)) }]
    localParams := [], enums := [], decls := [], processes := [], generates := [] }
private def addOne (e : PExpr) : PExpr := .binary (.m0 .add) e (.int 1)
private def bump := addOne (.paramRef "P" none)
private def shifted (e : PExpr) : PDim := ⟨e, e⟩
private def wrapped : PDecl :=
  { name := "v", type := .packed [⟨.int 1, .int 0⟩, shifted bump] none }
private def agrees (p : PDesign) (n : Int := 2147483647) (lib : List PDesign := []) : Bool :=
  match p.semGeometry lib [n] with | .ok () => true | _ => false
private def refused (p : PDesign) (n : Int := 2147483647) (lib : List PDesign := []) : Bool :=
  match p.semGeometry lib [n] with
  | .unsupported msg => msg.startsWith "int32 range:"
  | _ => false

-- IEEE 1800-2023 §§7.4, 11.5.1. Same total width, different inner labels.
#guard refused { input with decls := [wrapped] }
#guard agrees { input with decls := [wrapped] } 2147483646
#guard refused { input with decls := [{ wrapped with type := .packed [] none, unpackedDims := [shifted bump] }] }
#guard refused { input with decls := [{ wrapped with type := .packed [⟨bump, .int 0⟩] none }] }
#guard refused { input with decls := [{ wrapped with type := .unrecoverable none }] }
#guard refused { input with decls := [{ wrapped with unpackedDims := [shifted (.ident "unknown")] }] } 3
#guard agrees input 4
#guard match input.semGeometry [] [] with | .unsupported _ => true | _ => false

-- Mathematical packed sizes can exceed INT_MAX without any overflowing label.
#guard agrees { input with decls := [{ wrapped with type := .packed [⟨.int 46341, .int 0⟩, ⟨.int 46339, .int 0⟩] none }] }

-- §20.6. A prior declaration contributes its width to the next range.
private def a : PDecl := { name := "a", type := .packed [⟨.int 3, .int 0⟩] none }
private def b : PDecl := { name := "b", type := .packed [⟨.sysCall .bits (.ident "a"), .int 0⟩] none }
#guard agrees { input with decls := [a, b] }
#guard refused { input with decls := [b, a] }

-- §27.5. A live declaration after a long prefix must not disappear.
#guard agrees { input with generates := [.genIf (.int 0) [.decl wrapped] []] }
#guard refused { input with generates := List.replicate 70 (.genIf (.int 0) [] []) ++ [.decl wrapped] }
#guard refused { input with generates := [.genIf (.ident "bad") [] []] }
private def localDecl : PDecl :=
  { wrapped with type := .packed [shifted (addOne (.paramRef "L" none))] none }
private def scopedDecl : PDesign := { input with generates :=
    [.genIf (.int 1) [.localParam { name := "L", expr := .paramRef "P" none }, .decl localDecl] []] }
#guard agrees scopedDecl 4
#guard refused scopedDecl

-- §27.4. Check every iteration, not only the first.
private def loop (n : Int) : PDesign :=
  { input with generates := [.genFor none "i" (.int 0)
     (.binary .slt (.genvarRef "i") (.int n)) (.unary .inc (.genvarRef "i")) none
     [.decl { wrapped with type := .packed [shifted
       (.binary (.m0 .add) (.paramRef "P" none) (.genvarRef "i"))] none }]] }
#guard agrees (loop 1)
#guard refused (loop 2)

-- §23.2.2. Each child is checked at its actual point, even when its
-- default or the parent parameter would give the opposite answer.
private def parent (v : Int) : PDesign :=
  { input with name := "parent", generates :=
      [.inst { name := "u", module := "unit", params := [("P", .int v)] }] }
private def child := { input with decls := [wrapped] }
#guard agrees (parent 4) 2147483647 [child]
#guard refused (parent 2147483647) 4 [child]
#guard refused (parent 4) 4 []
#guard refused (parent 4) 4 [{ (parent 4) with name := "unit" }]

-- Module packages and localparams supply the bound at this point.
private def viaLocal (q : Int) : PDesign :=
  { input with
    packageParams := [("pkg", { name := "Q", default? := some (.int q) })]
    localParams := [{ name := "L", expr := .paramRef "Q" (some "pkg") }]
    decls := [localDecl] }
#guard agrees (viaLocal 8) 1
#guard refused (viaLocal 2147483647) 1
#guard refused { (viaLocal 8) with packageParams := [] } 1

-- The first iteration may have no declaration error but exhaust the
-- iteration budget before there is evidence for the entire generate.
#guard refused (loop 100) 0
#guard match (loop 100).semGeometry [] [0] with
  | .unsupported msg => msg.contains "timed out"
  | _ => false
-- Different trip counts must be detected even with an empty body.
#guard refused { input with generates :=
    [.genFor none "i" bump (.binary .slt (.genvarRef "i") (.int 0))
      (.unary .inc (.genvarRef "i")) none []] }

-- A live child uses the parent's local environment. A dead instance
-- requires no binding, even if its module is absent from the library.
#guard agrees { input with generates := [.genIf (.int 0) (parent 4).generates []] }
private def forwarded (e : PExpr) : PDesign :=
  { input with generates := [.inst { name := "u", module := "unit", params := [("P", e)] }] }

-- An exact hierarchy binder can supply the wrapped override. Refuse an
-- unbounded value that could leak into a later default before conversion.
private def supplied (e : PExpr) (n : Int) : Option Int := do
  let .ok env := input.paramEnvH { int32 := true } [n] | none
  let .inst i :: _ := (forwarded e).generates | none
  (← (i.given env child).toOption).head?.join

#guard match supplied bump 2147483647 with
  | some (-2147483648) => agrees (forwarded bump) 2147483647 [child]
  | _ => refused (forwarded bump) 2147483647 [child]

private def shift := PExpr.binary .ashr bump (.int 28)
#guard agrees (forwarded shift) 2147483646 [child]
#guard match supplied shift 2147483647 with
  | some (-8) => agrees (forwarded shift) 2147483647 [child]
  | _ => refused (forwarded shift) 2147483647 [child]

-- In a signed 64-bit target the addition precedes the shift at 64 bits.
-- Comparing in the initializer's own 32-bit type would reject the
-- correct override +8. The 32-bit target instead requires -8.
private def wideChild : PDesign :=
  { input with params :=
      [{ name := "P", type? := some (.packed [⟨.int 63, .int 0⟩] (some 64)),
         signed? := some true, default? := some (.int 0) }] }
#guard agrees (forwarded shift) 2147483647 [wideChild]
#guard agrees (forwarded shift) 2147483646 [wideChild]

-- IEEE 1800-2023 §§6.19–6.20. The declared type of a binding is itself
-- subject to dimension arithmetic even if no signal repeats its type.
private def typed : PDesign :=
  { input with params := input.params ++
      [{ name := "Q", type? := some wrapped.type, signed? := some false, default? := some (.int 0) }] }
private def localType : PDesign :=
  { input with localParams := [{ name := "Q", expr := .int 0, type? := some wrapped.type, signed? := some false }] }
private def enumType : PDesign :=
  { input with enums := [{ name := "t", base := wrapped.type, members := [] }] }
private def scopedType : PDesign :=
  { input with generates :=
      [.localParam { name := "Q", expr := .int 0, type? := some wrapped.type, signed? := some false }] }
#guard match typed.semGeometry [] [2147483647, 0] with | .unsupported _ => true | _ => false
#guard refused localType
#guard refused enumType
#guard refused scopedType
#guard match typed.semGeometry [] [2147483646, 0] with | .ok _ => true | _ => false
#guard agrees localType 2147483646
#guard agrees enumType 2147483646
#guard agrees scopedType 2147483646

-- A missing cached label is not a certificate, even if a fresh pass with
-- the prior dimension table would succeed (§20.7).
private def high : PDecl := { name := "b", type := .packed [⟨.sysCall .high (.ident "a"), .int 0⟩] none }
#guard refused { input with decls := [a, high] } 4

-- An omitted parameter is evaluated in the child's scope, following
-- earlier overrides. At INT_MAX the exact default is -8. The
-- declaration still has width two under either reading (§§6.20.2, 23.2.2).
private def q := PExpr.paramRef "Q" none
private def childDefault : PDesign :=
  { input with
    params := input.params ++
      [{ name := "Q", type? := input.params.head?.bind (·.type?),
         default? := some (.binary .ashr bump (.int 28)) }]
    decls := [{ name := "word", type := .packed [⟨.binary (.m0 .add) q (.int 10), .binary (.m0 .add) q (.int 9)⟩] none }] }

#guard agrees (parent 2147483646) 4 [childDefault]
#guard match childDefault.atPoint [some 2147483647, none] with
  | .ok (_, [_, -8]) => agrees (parent 2147483647) 4 [childDefault]
  | _ => refused (parent 2147483647) 4 [childDefault]
#guard agrees { input with generates :=
    [.inst { name := "u", module := "unit", params := [("P", .int 2147483647), ("Q", .int 4)] }] }
    4 [childDefault]
end Examples.«system-verilog».comb_lin.geometry
