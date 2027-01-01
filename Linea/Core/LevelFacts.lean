import Linea.Core.Levels

/-! Equalities along one layout path. For example, if v = max u v,
    the declaration level v covers a field at u on this path. -/
namespace Linea.Core.Scheme
abbrev Equalities (p : Nat) := List (Level p × Level p)

namespace Equalities
variable {p : Nat} {ρ : Fin p → Nat} {es : Equalities p}

def Hold (es : Equalities p) (ρ : Fin p → Nat) :=
  ∀ e ∈ es, e.1.eval ρ = e.2.eval ρ

/-- If one side fits, include the other in the bound. Only add a
    missing side, so repeated passes cannot keep enlarging the syntax. -/
private def includeSide (x a b : Level p) :=
  if a.le x && !b.le x then x.max b else x

private theorem include_eval {a b : Level p} (e : a.eval ρ = b.eval ρ) (x : Level p) :
    (includeSide x a b).eval ρ = x.eval ρ := by
  unfold includeSide
  split
  · rename_i k
    have le := (Level.le_iff a x).mp (Bool.and_eq_true_iff.mp k).1 ρ
    rw [Level.eval,← e, Nat.max_eq_left le]
  · rfl

private def pass (x : Level p) : Equalities p → Level p
  | [] => x
  | (a,b)::rest => pass (includeSide (includeSide x a b) b a) rest

private theorem pass_eval (h : Hold es ρ) (x : Level p) : (pass x es).eval ρ = x.eval ρ := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    have eq : a.eval ρ = b.eval ρ := h _ (.head _)
    rw [pass,ih (fun t m => h t (.tail _ m)),include_eval eq.symm,include_eval eq]

/-- One pass per equation allows for chains in reverse order.
    Soundness is independent of the number of passes. -/
private def close (es : Equalities p) (x : Level p) : Nat → Level p
  | 0 => x
  | k+1 => pass (close es x k) es

private theorem close_eval (h : Hold es ρ) (x : Level p) (k : Nat) :
    (close es x k).eval ρ = x.eval ρ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [close,pass_eval h,ih]

def equal (es : Equalities p) (u v : Level p) :=
  u.equal v || (close es u es.length).equal (close es v es.length)

theorem equal_sound (h : Hold es ρ) {u v : Level p} (ok : equal es u v = true) :
    u.eval ρ = v.eval ρ := by
  rcases Bool.or_eq_true_iff.mp ok with same | expanded
  · exact (Level.equal_iff _ _).mp same ρ
  · simpa only [close_eval h] using (Level.equal_iff _ _).mp expanded ρ

end Equalities
end Linea.Core.Scheme
