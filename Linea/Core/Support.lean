import Linea.Core.Lookup

/-! Support in a scope where all declaration slots are already allocated.
Even erased arguments and binder annotations count for conversion. -/
namespace Linea.Core
open Dispatch
variable {d n k m : Nat} {b : Bool}

def Within {k : Nat} (p : Fin k → Prop) : Term k → Prop
  | .var i => p i
  | .univ _ => True
  | .pi _ a t | .lam _ a t => Within p a ∧ Within (Slot.cons True p) t
  | .app _ f x => Within p f ∧ Within p x

theorem Within.rename {p : Fin n → Prop} {r : Fin m → Prop} {x : Term n}
    (h : Within p x) {s : Ren n m} (v : ∀ i, p i → r (s i)) : Within r (x.rename s) := by
  induction x generalizing m with
  | var i => exact v i h
  | univ => trivial
  | app _ _ _ ih jh => exact ⟨ih h.1 v,jh h.2 v⟩
  | lam _ _ _ ih jh | pi _ _ _ ih jh =>
    refine ⟨ih h.1 v,jh h.2 ?_⟩
    intro i
    cases i using Fin.cases
    · exact fun _ => True.intro
    · exact v _

theorem Within.subst {p : Fin n → Prop} {r : Fin m → Prop} {x : Term n}
    (h : Within p x) {s : Subst n m} (v : ∀ i, p i → Within r (s i)) : Within r (x.subst s) := by
  induction x generalizing m with
  | var i => exact v i h
  | univ => trivial
  | app _ _ _ ih jh => exact ⟨ih h.1 v,jh h.2 v⟩
  | lam _ _ _ ih jh | pi _ _ _ ih jh =>
    refine ⟨ih h.1 v,jh h.2 ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ => True.intro
    | succ j =>
      intro e
      exact (v j e).rename (s := Fin.succ) (fun _ h => h)

theorem Within.scope {p : Fin n → Bool} {x : Term n} (h : Literal.inScope p x = true) :
    Within (fun i => p i = true) x := by
  induction x with
  | var => exact h
  | univ => trivial
  | app _ _ _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ih a,jh b⟩
  | lam _ _ _ ih jh | pi _ _ _ ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨ih a,?_⟩
    have eq : (fun i => Slot.cons true p i = true) = Slot.cons True (fun i => p i = true) := by
      funext i
      cases i using Fin.cases
      · exact propext ⟨fun _ => .intro,fun _ => rfl⟩
      · rfl
    have u := jh b
    rw [eq] at u
    exact u

def allowed (p : Fin d → Prop) : Fin (d+n) → Prop := Slot.split (fun _ => True) p
def Uses (p : Fin d → Prop) (t : Term (d+n)) := Within (allowed p) t

namespace Uses
variable {p : Fin d → Prop} {r f x : Term (d+n)} {xs : Args (d+n)}
  {s : Subst (d+k) (d+n)} {j : Fin d}

theorem push : allowed (n := n+1) p = Slot.cons True (allowed (n := n) p) := by
  funext i
  cases i using Slot.cases (d := d) (n := n+1) with
  | l i =>
    rw [allowed,Slot.split_loc]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change True = allowed p (Slot.loc i)
      rw [allowed,Slot.split_loc]
  | g j =>
    rw [allowed,Slot.split_decl,Slot.decl_succ,Slot.cons_succ,allowed,Slot.split_decl]

theorem decl : Uses (n := n) p (head j) ↔ p j := by
  rw [Uses,head,Within,allowed,Slot.split_decl]

theorem app {q} : Uses p (.app q f x) ↔ Uses p f ∧ Uses p x := by rfl

theorem args : Uses p (applyArgs f xs) ↔ Uses p f ∧ ∀ a ∈ xs, Uses p a.2 := by
  induction xs generalizing f with
  | nil => simp [applyArgs]
  | cons a xs ih =>
    change Uses p (applyArgs (.app a.1 f a.2) xs) ↔ _
    rw [ih,app]
    simp only [List.forall_mem_cons,and_assoc]

theorem arg (ok : ∀ a ∈ xs, Uses p a.2) (i) : Uses p (Dispatch.arg xs i) := by
  unfold Dispatch.arg
  cases e : xs[i]? with
  | none => exact True.intro
  | some a => exact ok a (List.mem_of_getElem? e)

theorem indexed (i : Index d b k) (hi : i.before j = true)
    (hr : Uses p r) (hs : ∀ l, earlier j l = true → Uses p (s l)) :
    Uses p (i.applyTo r s) := by
  cases i with
  | none => exact hr
  | atTerm u => exact ⟨hr,(Within.scope (x := u) (p := earlier j) hi).subst hs⟩

theorem supply (D : Family d) (fs : Fields d b k) (h : fs.before j = true)
    (hr : Uses p r) (hf : Uses p f) (hs : ∀ l, earlier j l = true → Uses p (s l))
    (hx : ∀ a ∈ xs, Uses p a.2) : Uses p (Dispatch.supply D r f s fs xs) := by
  induction fs generalizing xs f with
  | result => cases xs <;> exact hf
  | field q a rest ih | child q a rest ih =>
    cases xs with
    | nil => exact hf
    | cons x xs =>
      obtain ⟨ha,hrest⟩ := Bool.and_eq_true_iff.mp h
      have px := hx x (.head _)
      rw [Dispatch.supply]
      refine ih hrest ?_ ?_ (fun a e => hx a (.tail _ e))
      · first | exact ⟨hf,px⟩ | exact ⟨⟨hf,px⟩,indexed a ha hr hs,px⟩
      · intro l
        cases l using Fin.cases with
        | zero => exact fun _ => px
        | succ i =>
          intro hi
          apply hs i
          cases i using Slot.cases (d := d) with
          | l i => simp [earlier,Slot.split_loc]
          | g i =>
            rw [← Slot.decl_succ,earlier,Slot.split_decl] at hi
            simpa only [earlier,Slot.split_decl] using hi

end Uses
end Linea.Core
