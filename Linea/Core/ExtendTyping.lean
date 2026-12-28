import Linea.Core.GrowTypes

namespace Linea.Core
variable {d e n : Nat} {ds : Library d} {es : Library e} (h : d ≤ e)

def Locals.grow {n} : Locals d n → Locals e n
  | .empty => .empty
  | .push l a => .push (grow l) (a.grow h)

theorem Library.grow_types (ok : ds.load = true) (ext : (ds.grow h ++ es).load = true)
    (i : Fin d) :
    (ds.grow h ++ es).types (Ren.extend (n := 0) h i) = (ds.types i).grow (n := 0) h := by
  obtain ⟨key,U,m,rfl⟩ := Library.covers ok i
  have t : ds.types (Slot.decl (n := 0) key.level) = U := Library.entry ok m
  rw [t,Ren.extend,Slot.split_decl]
  apply Library.entry (key := key.grow h) ext
  obtain ⟨D,hd,mem⟩ := List.mem_flatMap.mp m
  apply List.mem_flatMap.mpr
  refine ⟨D.grow h,List.mem_append_left _ (List.mem_map_of_mem hd),?_⟩
  rw [Family.grow_entries]
  exact List.mem_map_of_mem (f := fun a => (a.1.grow h,a.2.grow (n := 0) h)) mem

/-- Forward transport through extension. No claim about reconstructing
a typing derivation in the smaller context from a larger one. -/
theorem HasType.extend {x A : Term (d+n)} {l : Locals d n}
    (ok : ds.load = true) (ext : (ds.grow h ++ es).load = true)
    (t : Typed ds (l.context ds.signature) x A) :
    Typed (ds.grow h ++ es) ((l.grow h).context (ds.grow h ++ es).signature)
      (x.grow h) (A.grow h) := by
  have lookup {m} (u : Locals d m) (i : Fin (d+m)) :
      (u.grow h).context (ds.grow h ++ es).signature (Ren.extend h i) =
        (u.context ds.signature i).grow h := by
    induction u with
    | empty => exact Library.grow_types h ok ext i
    | push u a ih =>
      rw [Locals.grow,Locals.context,Locals.context,← Ren.lift_extend]
      cases i using Fin.cases with
      | zero => exact (Term.grow_weaken h a).symm
      | succ i =>
        simp only [Ren.lift,Context.push,Slot.cons_succ,ih,Term.grow_weaken]
  generalize eq : l.context ds.signature = Γ at t
  induction t with
  | var =>
    cases eq
    rw [← lookup]
    exact .var
  | univ => exact .univ
  | conv _ _ e ih jh => exact .conv (ih eq) (jh eq) ((e.grow h).append es)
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

theorem Locals.Valid.extend {l : Locals d n} (ok : ds.load = true)
    (ext : (ds.grow h ++ es).load = true) (v : l.Valid ds.signature (Conv ds)) :
    (l.grow h).Valid (ds.grow h ++ es).signature (Conv (ds.grow h ++ es)) := by
  induction l with
  | empty => trivial
  | push _ _ ih =>
    obtain ⟨a,i,t⟩ := v
    exact ⟨ih a,i,t.extend h ok ext⟩

end Linea.Core
