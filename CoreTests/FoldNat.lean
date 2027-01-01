import CoreTests.Prelude

/-! The equations in the prelude check computation at erased arguments.
Check the live body separately, before any reduction can discard a method. -/
namespace Tests.FoldNat
open Linea.Core Linea.Core.Checker Linea.Surface Tests.Prelude
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

-- The four locals, newest first, are n, step, seed and A.
private def stepType : T 2 :=
  .pi .zero (g "Nat") (.pi .one (.var 2) (.var 3))

private def signature : T 0 :=
  .pi .zero (.univ 0) (.pi .one (.var 0)
    (.pi .many stepType (.pi .one (g (n := 3) "Nat") (.var 3))))

private def locals : Locals width 4 :=
  .push (.push (.push (.push .empty (.univ 0)) (.var 0)) stepType) (g "Nat")

private def trial (body : T 4) (seed : Grade) (step := Grade.many) (input := Grade.one) :=
  let budget := Budget.extend input (Budget.extend step (Budget.extend seed (Budget.empty (n := 1))))
  verdict (tryCheck families 64 locals body (.var 3) budget)

-- Inspect the actual definition. Testing a call alone could just measure
-- the application grades supplied by the caller.
private def pays : Bool := Id.run do
  let .ok src := Linea.Library.preludeFile | return false
  let some fold := src.definitions.lookup "foldNat" | return false
  if h : src.size = width then
    let ty : Term width := h ▸ fold.type
    let term : Term width := h ▸ fold.term
    let .lam .zero _ (.lam .one _ (.lam .many _ (.lam .one _ body))) := term | return false
    return ty == signature && trial body .one == .accepted &&
      trial body .zero == .rejected && trial body .one .one == .rejected &&
      trial body .one .many .zero == .rejected
  return false

#guard pays

-- Supply the seed directly to the reusable base, with the same locals.
private def direct : T 4 :=
  .app .one (.app .many (.app .many
    (.app .zero (g "Nat.elim") (.lam .zero (g "Nat") (.var 4))) (.var 2)) (.var 1)) (.var 0)

#guard trial direct .many == .accepted
#guard trial direct .one == .rejected

-- Edit one ASCII fragment. String.replace and the default UInt8
-- comparison both depend on Classical.choice.
local instance : BEq UInt8 := ⟨fun a b => decide (a.toNat = b.toNat)⟩

private def change (before after : List UInt8) : List UInt8 → List UInt8
  | [] => []
  | b :: bs =>
    if before.isPrefixOf (b :: bs) then after ++ (b :: bs).drop before.length
    else b :: change before after bs

-- Change just the method or base in the checked file. Require a type
-- error at the selected equation, so an earlier failure cannot pass.
private def failsEquation (before after : String) (index : Nat) : Bool := Id.run do
  let some fold := Linea.Prelude.sources.getLast? | return false
  let bytes := change before.toUTF8.data.toList after.toUTF8.data.toList fold.bytes.data.toList
  let source := ByteArray.mk bytes.toArray
  let .ok (_,rows) := ModuleSyntax.rows source | return false
  let pairs := rows.dropWhile fun row => !(row.head?.any (·.text == "_"))
  let some sigLine := pairs[index*2]? | return false
  let some eqLine := pairs[index*2+1]? | return false
  let .ok eqn := ModuleSyntax.equation sigLine eqLine | return false
  let inputs := Linea.Prelude.sources.dropLast ++ [{fold with bytes := source}]
  let .error ⟨i,.invalid d⟩ := Linea.Modules.bootstrap inputs | return false
  return i.path == fold.path && eqn.name.binding.isNone && decide (d.category = .typing ∧
    d.note.map Prod.fst = some eqn.signature.site ∧ d.site.line = eqn.body.site.line)

#guard failsEquation "(\\x -> x)" "(\\x -> step N.Zero x)" 0
#guard failsEquation "step k (rec x)" "rec x" 1
#guard failsEquation "step k (rec x)" "step N.Zero (rec x)" 1

end Tests.FoldNat
