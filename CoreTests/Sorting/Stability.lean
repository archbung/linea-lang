import CoreTests.Sorting

/-! Check one internal stability proof on an unknown vector. The open
Core target uses the sorter and bins from the original client. -/
namespace Tests.Sorting.Stability
open Linea.Core Checker Tests.Prelude Linea.Surface
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one

def proofSource := include_str "../../examples/stability.linea"
def combined := source ++ proofSource

-- Strip just the three erased binders. Assemble the expected type and
-- telescope independently, without reading the proof's result type.
def checks : Bool := Id.run do
  let .ok pre := Linea.Library.preludeAt 512 | return false
  let .ok s := pre.client combined.toUTF8 | return false
  let some c := code s | return false
  let some bins := closed s "bins" | return false
  let some (.lam .zero _ (.lam .zero _ (.lam .zero _ proof))) := closed s "sortStable"
    | return false
  let .app .zero _ induction := proof | return false
  let l : Locals width 3 := .push (.push (.push .empty (.univ 0)) (g "Nat"))
    (g "Vec" ·₀ c.row (.var 1) ·₀ .var 0)
  let list : T 3 := g "List" ·₀ .var 2
  let pair := g "Sigma" ·₀ list ·₀ .lam .zero list list.weaken
  let observe : T 3 := Code.lift bins ·₀ .var 2 ·₀ .var 1
  let before := observe ·₁ .var 0
  let after := observe ·₁ c.run (.var 2) (.var 1) (.var 0)
  let target := g "Id" ·₀ pair ·₀ after ·₀ before
  let test := fun t => verdict (tryCheck families s.env.fuel l t target Budget.empty)
  -- The full term pays nothing. Running the induction outside the
  -- erased argument would consume the vector.
  return test proof == .accepted &&
    test (g "Id.Refl" ·₀ pair ·₀ before) == .rejected &&
    !Usage.check (n := 3) families.signature induction Budget.empty &&
    test induction == .rejected

#guard checks

private def input : Rows := [(true,0),(false,1),(false,2)]
private def reversed : Rows := [(false,2),(false,1),(true,0)]
private def reverseTies : Route input reversed :=
  .trans (route input) (.swap (false,1) (false,2) [(true,0)])

-- Check a passing scan and a permutation from the input to each
-- proposed output. The last equation alone asks for stable ties.
private def control {output : Rows} (p : Route input output) :=
  let n := numeral 3
  let before := vector input
  let after := vector output
  let args := "(%0 A : Type) -> (%0 p0 : A) -> (%0 p1 : A) -> (%0 p2 : A) ->"
  let flag := s!"(Pack On {after})"
  let report := s!"Report A {n}"
  let binsTy := "Bins A"
  let bins := s!"bins A {n} {before}"
  s!"_ : {args} Id (Report A {n}) (scan A {n} {after} Off) {flag}
_ A p0 p1 p2 = {reflAt report flag}

_ : {args} {rules} R {n} {before} {after}
_ A p0 p1 p2 R nil keep swap trans = {emit p}

_ : {args} Id (Bins A) (bins A {n} {after}) (bins A {n} {before})
_ A p0 p1 p2 = {reflAt binsTy bins}"

#guard (extra (control (route input))).isOk
#guard match extra (control reverseTies) with
  | .error (.invalid d) =>
    decide (d.category = .typing ∧ d.site.line = ((control reverseTies).splitOn "\n").length)
  | _ => false

end Tests.Sorting.Stability
