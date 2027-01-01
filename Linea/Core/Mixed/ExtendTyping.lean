import Linea.Core.ExtendTyping
import Linea.Core.Mixed.Static
import Linea.Core.Mixed.MoveSignatures

/-! Transport typing and local validity from a loaded prefix to a loaded
extension. No reverse typing claim or usage premise is involved. -/
namespace Linea.Core.Mixed
variable {d e n : Nat} {ds : Library d} {es : Library e} (h : d ≤ e)

theorem prefix_entry {k : Key d} {U : Term d} (ok : load ds = true) (es : Library e)
    (mem : (k,U) ∈ entries ds) :
    (k.grow h, U.grow (n := 0) h) ∈ entries (relocate h ds ++ es) := by
  obtain ⟨b,hb,row⟩ := List.mem_flatMap.mp mem
  apply List.mem_flatMap.mpr
  refine ⟨b.grow h,List.mem_append_left _ (List.mem_map_of_mem hb),?_⟩
  have cat : catalog (relocate h ds ++ es) =
      (catalog ds).map (Instance.grow h) ++ catalog es := by
    rw [← catalog_relocate]
    simp only [catalog,List.filterMap_append]
  rw [cat]
  have grown := List.mem_map_of_mem (f := fun a => (a.1.grow h,a.2.grow (n := 0) h)) row
  cases b with
  | data a =>
    rw [Block.grow,Block.entries,Instance.grow,Family.grow_entries]
    exact grown
  | codata B =>
    rw [Block.grow,receiver_entries_grow h _ (receiver_formed ok hb).1]
    exact grown

theorem prefix_types (ok : load ds = true) (ext : load (relocate h ds ++ es) = true)
    (i : Fin d) :
    types (relocate h ds ++ es) (Ren.extend (n := 0) h i) = (types ds i).grow (n := 0) h := by
  have hit : i.rev.val ∈ (entries ds).map (fun e => e.1.level.val) := by
    rw [(layout (ordered ok)).1]
    exact List.mem_range.mpr i.rev.isLt
  obtain ⟨⟨k,U⟩,mem,eq⟩ := List.mem_map.mp hit
  have he : Slot.decl (n := 0) k.level = i := by
    have level : k.level = i.rev := Fin.ext eq
    rw [level]
    apply Fin.ext
    simp only [Slot.decl,Fin.rev]
    omega
  subst i
  have t : types ds (Slot.decl (n := 0) k.level) = U := entry (ordered ok) mem
  rw [t,Ren.extend,Slot.split_decl]
  exact entry (ordered ext) (prefix_entry h ok es mem)

/-- Forward transport through extension. No claim about reconstructing
a typing derivation in the smaller context from a larger one. -/
theorem Typed.extend {x A : Term (d+n)} {l : Locals d n}
    (ok : load ds = true) (ext : load (relocate h ds ++ es) = true)
    (t : Typed ds (l.context (signature ds)) x A) :
    Typed (relocate h ds ++ es) ((l.grow h).context (signature (relocate h ds ++ es)))
      (x.grow h) (A.grow h) := by
  have lookup {m} (u : Locals d m) (i : Fin (d+m)) :
      (u.grow h).context (signature (relocate h ds ++ es)) (Ren.extend h i) =
        (u.context (signature ds) i).grow h := by
    induction u with
    | empty => exact prefix_types h ok ext i
    | push u a ih =>
      rw [Locals.grow,Locals.context,Locals.context,← Ren.lift_extend]
      cases i using Fin.cases with
      | zero => exact (Term.grow_weaken h a).symm
      | succ i =>
        simp only [Ren.lift,Context.push,Slot.cons_succ,ih,Term.grow_weaken]
  generalize eq : l.context (signature ds) = Γ at t
  induction t with
  | var =>
    cases eq
    rw [← lookup]
    exact .var
  | univ => exact .univ
  | conv _ _ e ih jh =>
    apply HasType.conv (ih eq) (jh eq)
    obtain ⟨_,eq,fresh⟩ := prefix_program h ok ext
    rw [eq]
    exact e.grow h fresh
  | @pi _ _ a _ _ _ _ _ _ ih jh =>
    cases eq
    rw [Term.grow_pi]
    exact .pi (ih (l := l) rfl) (jh (l := l.push a) rfl)
  | @lam _ _ a _ _ _ _ _ _ _ _ ih jh kh =>
    cases eq
    rw [Term.grow_lam,Term.grow_pi]
    exact .lam (ih (l := l) rfl) (jh (l := l.push a) rfl) (kh (l := l.push a) rfl)
  | @app _ _ a _ _ _ _ _ _ _ _ _ _ ih jh kh lh =>
    cases eq
    rw [Term.grow_app,Term.grow_instantiate]
    have f := kh (l := l) rfl
    rw [Term.grow_pi] at f
    exact .app (ih (l := l) rfl) (jh (l := l.push a) rfl) f (lh (l := l) rfl)

theorem valid_extend {l : Locals d n} (ok : load ds = true)
    (ext : load (relocate h ds ++ es) = true) (v : l.Valid (signature ds) (Conv (program ds))) :
    (l.grow h).Valid (signature (relocate h ds ++ es)) (Conv (program (relocate h ds ++ es))) := by
  induction l with
  | empty => trivial
  | push _ _ ih =>
    obtain ⟨a,i,t⟩ := v
    exact ⟨ih a,i,Typed.extend h ok ext t⟩

end Linea.Core.Mixed
