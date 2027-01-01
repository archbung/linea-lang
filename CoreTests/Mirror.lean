import CoreTests.Prelude

/-! Check the result with its evidence on an unknown tree. Only the tree
pays for the result. The type, depth and proof need no live inputs. -/
namespace Tests.Mirror
open Linea.Core Checker Tests.Prelude
local instance : BEq String := ⟨fun a b => decide (a = b)⟩
local infixl:70 " ·₀ " => Term.app Grade.zero

def source : String := include_str "../examples/mirror.linea"
def locals : Locals width 3 :=
  .push (.push (.push .empty (.univ 0)) (g "Nat")) (g "Tree" ·₀ .var 1 ·₀ .var 0)

def opened (s : Linea.Surface.Source) (name : String) (q : Grade) : Option (T 3 × T 3) := do
  let entry ← s.definitions.lookup name
  if h : s.size = width then
    let t : Term width := h ▸ entry.term
    let a : Term width := h ▸ entry.type
    let .lam .zero _ (.lam .zero _ (.lam p _ v)) := t | none
    let .pi .zero _ (.pi .zero _ (.pi r _ b)) := a | none
    guard (p == q && r == q)
    return (v,b)
  else none

def checks : Bool := Id.run do
  let .ok s := Linea.Library.check source | return false
  let some (proof,claim) := opened s "involution" .zero | return false
  let some (result,post) := opened s "checkedMirror" .one | return false
  let .app .zero _ induction := proof | return false
  let trial := fun t a u => verdict (tryCheck families s.env.fuel locals t a u)
  let tree : T 3 := g "Tree" ·₀ .var 2 ·₀ .var 1
  return trial proof claim Budget.empty == .accepted &&
    trial (g "Id.Refl" ·₀ tree ·₀ .var 0) claim Budget.empty == .rejected &&
    verdict (tryEqual families s.env.fuel locals induction induction claim) == .accepted &&
    trial induction claim (Budget.single 0) == .rejected &&
    trial induction claim (fun _ => .many) == .rejected &&
    trial result post (Budget.single 0) == .accepted &&
    trial result post Budget.empty == .rejected

#guard checks

-- In the context A, k, t only t has a nonzero allowance. The row
-- for its image can be any budget, including one shared across branches.
private def treeRow (u : Budget m) : Matrix 3 m where
  act a := Budget.scale (a 0) u
  nil := rfl
  sum a b := by
    funext i
    simp only [Budget.scale, Budget.add]
    cases a 0 <;> cases b 0 <;> cases u i <;> rfl
  mul q a := by
    funext i
    simp only [Budget.scale]
    cases q <;> cases a 0 <;> cases u i <;> rfl
  mono h i := by
    have aux (a b c : Grade) (p : a ≤ b) : a.times c ≤ b.times c := by
      cases a <;> cases b <;> cases c <;> revert p <;> decide
    exact aux _ _ _ (h 0)

/-- Specialize the open check to any typed substitution. Each finite
reduct retains the substituted result type and the tree's allowance. -/
theorem residuals {ds : Library width} {t a : T 3} {r : Locals width m}
    {s : Subst (width+3) (width+m)} {u : Budget m} {out : T m}
    (checked : Judgment ds locals t a (Budget.single 0))
    (valid : r.Valid ds.signature (Mixed.Conv ds.program)) (fixed : Fixed s)
    (typed : Mixed.Images ds (locals.context ds.signature) (r.context ds.signature) s)
    (paid : Usage.Demand ds.signature (s (Slot.loc 0)) u)
    (path : Mixed.Steps ds.program (t.subst s) out) : Judgment ds r out (a.subst s) u := by
  have row : (treeRow u).act (Budget.single 0) = u := Budget.scale_one u
  have pay : Usage.Rows ds.signature s (treeRow u) (Budget.single 0) := by
    intro i live
    by_cases e : i = 0
    · subst i
      rw [row]
      exact paid
    · simp [Budget.single, e] at live
  have h := Mixed.Checked.preserve (Library.loaded checked.1)
    (Mixed.Checked.subst checked.2 valid fixed typed pay) path
  rw [row] at h
  exact ⟨checked.1, h⟩

end Tests.Mirror
