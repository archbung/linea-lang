import Linea.Core.Substitution

/-!
# Declarations and local binders

The first `d` slots in introduction order are declarations, followed by `n`
locals. Local indices count back from the newest binder. Declaration levels
count forward from the oldest declaration. Appending a declaration changes
its predecessors' indices but preserves their levels.
-/
namespace Linea.Core
variable {d e f n m k : Nat}

namespace Slot

def loc (i : Fin n) : Fin (d+n) := ⟨i.val, by omega⟩

/-- Skip the locals and reverse the declaration level. With two declarations
and one local, level 0 occupies slot 2. A new local shifts it to slot 3. -/
def decl (c : Fin d) : Fin (d+n) := ⟨n + (d - 1 - c.val), by omega⟩

/-- With no locals, reversing a declaration slot recovers its level. -/
theorem decl_rev (c : Fin d) : (decl (n := 0) c).rev = c := by
  apply Fin.ext
  simp only [Fin.rev,decl]
  omega

theorem decl_succ (c : Fin d) : decl (n := n+1) c = (decl c).succ := by
  apply Fin.ext
  simp only [decl, Fin.val_succ]
  omega

/-- Define a map by its action on local indices and declaration levels. -/
def split {α : Type} (l : Fin n → α) (g : Fin d → α) (i : Fin (d+n)) : α :=
  if h : i.val < n then l ⟨i.val, h⟩ else g ⟨d - 1 - (i.val - n), by omega⟩

theorem split_loc {α : Type} (l : Fin n → α) (g : Fin d → α) (i : Fin n) :
    split l g (loc i) = l i := by
  simp [split, loc]

theorem split_decl {α : Type} (l : Fin n → α) (g : Fin d → α) (c : Fin d) :
    split l g (decl c) = g c := by
  unfold split
  rw [dite_eq_right (by simp [decl])]
  congr 1
  apply Fin.ext
  simp only [decl]
  omega

theorem cases {P : Fin (d+n) → Prop} (l : ∀ i : Fin n, P (loc i))
    (g : ∀ c : Fin d, P (decl c)) (i : Fin (d+n)) : P i := by
  by_cases h : i.val < n
  · exact l ⟨i.val, h⟩
  · let c : Fin d := ⟨d - 1 - (i.val - n), by omega⟩
    have eq : decl (n := n) c = i := by
      apply Fin.ext
      simp only [decl, c]
      omega
    exact eq ▸ g c

end Slot
open Slot

/-- Admissible maps preserve every old declaration as a variable at its
original level. Taking `d = e` gives the fixed-prefix condition. -/
def Subst.Preserves (h : d ≤ e) (s : Subst (d+n) (e+m)) : Prop :=
  ∀ c : Fin d, s (decl c) = .var (decl (c.castLE h))

theorem Subst.preserves_id :
    Preserves (n := n) (m := n) (Nat.le_refl d) Term.var := fun _ => rfl

theorem Term.subst_decl {s : Subst (d+n) (e+m)} {h : d ≤ e}
    (hs : Subst.Preserves h s) (c : Fin d) :
    (var (decl c)).subst s = var (decl (c.castLE h)) := hs c

/-- Supply just the local images. Declaration images are determined. -/
def Subst.ofLocals (h : d ≤ e) (s : Fin n → Term (e+m)) : Subst (d+n) (e+m) :=
  Slot.split s (fun c => .var (decl (c.castLE h)))

theorem Subst.preserves_ofLocals (h : d ≤ e) (s : Fin n → Term (e+m)) :
    Preserves h (ofLocals h s) := fun c => split_decl _ _ c

theorem Subst.ofLocals_loc (h : d ≤ e) (s : Fin n → Term (e+m)) (i : Fin n) :
    ofLocals h s (loc i) = s i := split_loc _ _ i

theorem Subst.Preserves.lift {s : Subst (d+n) (e+m)} {h : d ≤ e}
    (hs : Preserves h s) :
    Preserves (n := n+1) (m := m+1) h (Subst.lift s) := by
  intro c
  rw [decl_succ, decl_succ (n := m)]
  change (s (decl c)).weaken = _
  rw [hs c]
  rfl

theorem Subst.Preserves.comp {s : Subst (d+n) (e+m)} {p : Subst (e+m) (f+k)}
    {h : d ≤ e} {j : e ≤ f} (hs : Preserves h s) (hp : Preserves j p) :
    Preserves (Nat.le_trans h j) (fun i => (s i).subst p) := by
  intro c
  simp only [hs c, Term.subst, hp (c.castLE h), Fin.castLE_castLE]

theorem Subst.preserves_instantiate (x : Term (d+n)) :
    Preserves (n := n+1) (m := n) (Nat.le_refl d) (Fin.cases x Term.var) := by
  intro c
  rw [decl_succ]
  rfl

/-- Insert new declarations between the old prefix and the locals. -/
def Ren.extend (h : d ≤ e) : Ren (d+n) (e+n) :=
  Slot.split loc (fun c => decl (c.castLE h))

theorem Ren.lift_extend (h : d ≤ e) :
    Ren.lift (extend (n := n) h) = extend (n := n+1) h := by
  funext i
  cases i using Fin.cases with
  | zero =>
    change loc (0 : Fin (n+1)) = extend (n := n+1) h (loc 0)
    rw [extend, split_loc]
  | succ i =>
    change (extend h i).succ = extend (n := n+1) h i.succ
    cases i using Slot.cases (d := d) (n := n) with
    | l i =>
      change (extend h (loc i)).succ = extend (n := n+1) h (loc i.succ)
      rw [extend, split_loc, extend, split_loc]
      rfl
    | g c =>
      rw [← decl_succ, extend, split_decl, extend, split_decl, decl_succ]

def Term.grow (h : d ≤ e) (t : Term (d+n)) : Term (e+n) := t.rename (Ren.extend h)

theorem Term.grow_loc (h : d ≤ e) (i : Fin n) :
    grow (n := n) h (var (loc i)) = var (loc i) := by
  simp only [grow, rename, Ren.extend, split_loc]

theorem Term.grow_decl (h : d ≤ e) (c : Fin d) :
    grow (n := n) h (var (decl c)) = var (decl (c.castLE h)) := by
  simp only [grow, rename, Ren.extend, split_decl]

theorem Term.grow_self (t : Term (d+n)) : t.grow (Nat.le_refl d) = t := by
  have same : Ren.extend (n := n) (Nat.le_refl d) = id := by
    funext i
    cases i using Slot.cases (d := d) (n := n) <;>
      simp only [Ren.extend, split_loc, split_decl, id_eq, Fin.castLE_refl]
  rw [grow, same, rename_id]

theorem Term.grow_grow (h : d ≤ e) (j : e ≤ f) (t : Term (d+n)) :
    (t.grow h).grow j = t.grow (Nat.le_trans h j) := by
  unfold grow
  rw [rename_rename]
  apply congrArg (fun r => t.rename r)
  funext i
  cases i using Slot.cases (d := d) (n := n) <;>
    simp only [Ren.extend, split_loc, split_decl, Fin.castLE_castLE]

/-- Extend a substitution to the larger table, keeping new declarations fixed too. -/
def Subst.grow (h : d ≤ e) (s : Subst (d+n) (d+m)) : Subst (e+n) (e+m) :=
  ofLocals (Nat.le_refl e) (fun i => (s (loc i)).grow h)

theorem Subst.preserves_grow (h : d ≤ e) (s : Subst (d+n) (d+m)) :
    Preserves (Nat.le_refl e) (grow h s) := preserves_ofLocals _ _

/-- Growing the prefix commutes with any substitution that fixes
the old declarations. -/
theorem Term.grow_subst (h : d ≤ e) {s : Subst (d+n) (d+m)}
    (hs : Subst.Preserves (Nat.le_refl d) s) (t : Term (d+n)) :
    (t.subst s).grow h = (t.grow h).subst (Subst.grow h s) := by
  unfold grow
  rw [rename_subst, subst_rename]
  apply congrArg (fun p => t.subst p)
  funext i
  cases i using Slot.cases (d := d) (n := n) with
  | l i => simp only [Ren.extend, split_loc, Subst.grow, Subst.ofLocals, grow]
  | g c => simp only [hs c, rename, Ren.extend, split_decl, Subst.grow, Subst.ofLocals, Fin.castLE_castLE]

theorem Term.grow_instantiate (h : d ≤ e) (t : Term (d+(n+1))) (x : Term (d+n)) :
    (t.instantiate x).grow h = (t.grow (n := n+1) h).instantiate (x.grow h) := by
  unfold grow
  rw [rename_instantiate, Ren.lift_extend]

end Linea.Core
