import Linea.Core.Mixed.MarkDispatch

/-! Reducing the method spine first is accounted for by reducing
each copy in the compiled arm afterwards. -/
namespace Linea.Core.Mixed.Marked
open Dispatch (Args head applyArgs head_inj)
variable {d n : Nat} {ds : Program d} {r : Code d}
  {w : Term (d+n)} {xs ys : Args (d+n)}

theorem prefixOfArgs {l : Fin d} (sn : ∀ z ∈ xs, StronglyNormalizing ds z.2)
    (short : Short ds l xs.length) :
    Prefix ds l xs.length (applyArgs (head l) xs) := by
  rw [← List.reverse_reverse xs] at sn short ⊢
  generalize xs.reverse = vs at sn short ⊢
  induction vs with
  | nil => exact Prefix.head _
  | cons p vs ih =>
    obtain ⟨q,x⟩ := p
    rw [List.reverse_cons] at sn short ⊢
    rw [List.length_append,List.length_singleton] at short
    have pr := ih (fun z hz => sn _ (List.mem_append_left _ hz))
      (fun u h => Nat.le_of_succ_le (short u h))
    rw [Dispatch.append,List.length_append,List.length_singleton]
    exact pr.arg short _ (sn (q,x) (by simp))

/-- Contract first, then reduce each copy. -/
private theorem liftRoot (a : Arm d) {g : Term (d+n)}
    (hd : lookup ds r.key = some r)
    (len : xs.length = r.grades.length)
    (p : Steps ds (applyArgs (head r.key) xs) g) :
    ∃ vs, g = applyArgs (head r.key) vs ∧ xs.map Prod.fst = vs.map Prod.fst ∧
      Steps ds (a.run xs ys) (a.run vs ys) := by
  induction p with
  | nil => exact ⟨xs,rfl,rfl,.nil⟩
  | snoc _ e ih =>
    obtain ⟨zs,rfl,eq,path⟩ := ih
    have ll : zs.length = xs.length := by simpa using congrArg List.length eq.symm
    obtain ⟨vs,rfl,rel⟩ := (step_par e).spine_inv (by
      intro us l t ce
      obtain ⟨u,h,k⟩ := step_head ce
      rw [hd] at h
      cases h
      omega)
    have idrel : ArgsRel (Par ds) ys ys := by
      clear path
      induction ys with
      | nil => exact .nil
      | cons h _ ih => exact .cons (.refl h.2) ih
    have grades : ∀ {us vs : Args (d+n)}, ArgsRel (Par ds) us vs →
        us.map Prod.fst = vs.map Prod.fst := by
      intro us vs h
      induction h <;> simp_all only [List.map_cons,List.map_nil]
    exact ⟨vs,rfl,eq.trans (grades rel),path.trans (Arm.run_par a rel idrel).steps⟩

theorem saturated {X : Pred (d+n)}
    (hd : lookup ds r.key = some r)
    (len : xs.length = r.grades.length)
    (sn : ∀ z ∈ xs, StronglyNormalizing ds z.2) (sw : StronglyNormalizing ds w)
    (cx : Candidate ds X)
    (roots : ∀ (a : Arm d) ys, select r a.key = some a →
        ys.map Prod.fst = a.grades → Steps ds w (applyArgs (head a.key) ys) →
        X (a.run xs ys)) :
    X (.app r.grade (applyArgs (head r.key) xs) w) := by
  have pre := prefixOfArgs (l := r.key) sn (by
    intro u h
    rw [hd] at h
    cases h
    exact Nat.le_of_eq len)
  refine application cx pre.sn sw (fun v y p _ => pre.saturated hd len v y p) pre.noBeta ?_
  intro g z u p s e
  obtain ⟨r',a,vs,ys,m,eq,rfl⟩ := parts e
  rw [call] at eq
  obtain ⟨_,rfl,rfl⟩ := Term.app.inj eq
  obtain ⟨us,eq,_⟩ := pre.shape _ p
  have h := m.elim
  rw [(head_inj eq).1,hd] at h
  cases h
  obtain ⟨as,eq,_,path⟩ := liftRoot a (ys := ys) hd len p
  rw [← (head_inj eq).2] at path
  exact cx.down (roots a ys m.ctor m.fields s) path

end Linea.Core.Mixed.Marked
