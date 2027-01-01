import Linea.Core.Semantics.Operations

/-! Graph fixed points by finite approximation. The stages let us
compare a table with an extension even when loading gives no proof
that the operations in either table realize their types. -/
namespace Linea.Core.Mixed.Graph
open Semantics Domain Operations

def stage (f : D → D) : Nat → D
  | 0 => emp
  | n+1 => f (stage f n)

def limit (f : D → D) : D := fun t => ∃ n, stage f n t

private theorem mono {f : D → D} (h : Cont f) {x y : D} (le : ∀ t, x t → y t) :
    ∀ t, f x t → f y t := by
  intro t hxt
  obtain ⟨_,p,q⟩ := h t x hxt
  exact q y fun u hu => le u (p u hu)

private theorem later {f : D → D} (h : Cont f) {n m : Nat} (le : n ≤ m) :
    ∀ t, stage f n t → stage f m t := by
  induction n generalizing m with
  | zero => exact fun _ ht => False.elim ht
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero n le)
    | succ m => exact mono h (ih (Nat.le_of_succ_le_succ le))

private theorem finite {f : D → D} (h : Cont f) (s : List Token)
    (p : subD s (limit f)) : ∃ n, subD s (stage f n) := by
  induction s with
  | nil => exact ⟨0, by simp [subD]⟩
  | cons t ts ih =>
    obtain ⟨i,hi⟩ := p t List.mem_cons_self
    obtain ⟨j,hj⟩ := ih fun u hu => p _ (List.mem_cons_of_mem _ hu)
    refine ⟨max i j, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | mem
    · exact later h (Nat.le_max_left i j) _ hi
    · exact later h (Nat.le_max_right i j) _ (hj _ mem)

theorem unfold_limit {f : D → D} (h : Cont f) : limit f = f (limit f) := by
  funext t
  apply propext
  constructor
  · rintro ⟨n,ht⟩
    cases n with
    | zero => exact False.elim ht
    | succ n => exact mono h (x := stage f n) (fun _ hu => ⟨n,hu⟩) t ht
  · intro ht
    obtain ⟨s,p,q⟩ := h t _ ht
    obtain ⟨n,hn⟩ := finite h s p
    exact ⟨n+1,q _ hn⟩

theorem limit_cont {f : D → D → D}
    (h : ∀ {g : D → D}, Cont g → Cont (fun x => f x (g x))) :
    Cont (fun x => limit (f x)) := by
  have stages (n : Nat) : Cont (fun x => stage (f x) n) := by
    induction n with
    | zero => exact .cst _
    | succ n ih => exact h ih
  exact fun t => Open.ex (fun n => stages n t)

/-- Projection counts forward from the first stored graph. -/
def project : Nat → D → D
  | 0, w => L w
  | i+1, w => project i (R w)

theorem project_cont (j : Nat) {w : D → D} (h : Cont w) :
    Cont (fun x => project j (w x)) := by
  induction j generalizing w with
  | zero => exact h.l
  | succ _ ih => exact ih h.r

theorem project_pack {xs : List D} {i : Nat} {x : D} (h : xs[i]? = some x) :
    project i (pack xs) = x := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero => exact Option.some.inj h
    | succ i => exact ih (i := i) h

theorem project_limit (i : Nat) (f : D → D) (t : Token) :
    project i (limit f) t ↔ ∃ n, project i (stage f n) t := by
  have proj (j : Nat) (u : Token) : ∃ v, ∀ x, project j x u = x v := by
    induction j with
    | zero => exact ⟨.left _,fun _ => rfl⟩
    | succ _ ih =>
      obtain ⟨v,hv⟩ := ih
      exact ⟨.right v,fun x => hv (R x)⟩
  obtain ⟨_,h⟩ := proj i t
  simp only [h, limit]

theorem pack_cont {α : Type} (xs : List α) {f : D → α → D}
    (h : ∀ a ∈ xs, Cont (fun x => f x a)) :
    Cont (fun x => pack (xs.map (f x))) := by
  induction xs with
  | nil => exact .cst _
  | cons a xs ih =>
    rw [List.forall_mem_cons] at h
    exact .mk _ h.1 (ih h.2)

end Linea.Core.Mixed.Graph
