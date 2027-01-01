import Linea.Core.Mixed.NormOpsFold
import Linea.Core.Mixed.NormOpsSat
import Linea.Core.Mixed.ObserveTypedObserver

/-! Open the uniform parameters and optional index of each receiver,
observer and roll. The remaining arguments use the actual generated
domain and answer under the same substitution. -/
namespace Linea.Core.Mixed.Marked
open Dispatch Observation
variable {d k n : Nat} {ds : Library d} {B : Receiver d} {M : Atoms ds}

theorem rigidArgs {l : Fin d} {xs : Args (d+n)} (h : lookup (program ds) l = none)
    (sn : ∀ a ∈ xs, StronglyNormalizing (program ds) a.2) :
    HeadSN (program ds) (applyArgs (head l) xs) := by
  intro m r hr ys sy
  rw [Term.rename_eq_subst,apply_subst,Term.subst_decl hr.fixed.images,Fin.castLE_refl,← Dispatch.append]
  refine (prefixOfArgs ?_ (by intro D e; rw [h] at e; contradiction)).sn
  intro z hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    have v := hr.sn (sn a ha)
    rw [Term.rename_eq_subst] at v
    exact v
  · exact sy z hz

private theorem openFormals {p : Parameters d k} {a : Option (Term (d+k))}
    {s : Subst (d+depth k a.isSome) (d+n)} (hs : Fixed s)
    (h : ParamComp M (formals p a) s) :
    ∃ (t : Subst (d+k) (d+n)) (i : Index d a.isSome n),
      Fixed t ∧ ParamComp M p t ∧ GoodAt M t a i ∧ s = extend t i := by
  cases a with
  | none => exact ⟨s,.none,hs,h,trivial,rfl⟩
  | some A =>
    change Subst (d+k+1) (d+n) at s
    let t : Subst (d+k) (d+n) := fun j => s j.succ
    have sub (C : Term (d+k)) : C.weaken.subst s = C.subst t := by
      rw [Term.weaken,Term.subst_rename]
    refine ⟨t,.atTerm (s 0),?_,?_,?_,?_⟩
    · intro j
      unfold t
      rw [← Slot.decl_succ]
      exact hs j
    · intro j
      rw [← sub]
      exact h j.succ
    · rw [GoodAt,← sub]
      exact h (0 : Fin (k+1))
    · funext j
      cases j using Fin.cases <;> rfl

private theorem openValues (p : Parameters d k) (a : Option (Term (d+k)))
    (s : Subst (d+k) (d+n)) (i : Index d a.isSome n) :
    uniform .zero ((formals p a).values (extend s i)) =
      uniform .zero (p.values s) ++ suffix i := by
  cases a <;> cases i
  · exact (List.append_nil _).symm
  · simp only [formals,Parameters.values,uniform,List.map_append]; rfl

private theorem openDomain (B : Receiver d) (s : Subst (d+B.arity) (d+n))
    (i : Index d B.index.isSome n) :
    (domain B).subst (extend s i) = applyArgs (B.head.subst s) (suffix i) := by
  unfold domain
  generalize B.index.isSome = b at i
  cases i with
  | none => rfl
  | atTerm x =>
    change (Term.app .zero B.head.weaken (.var (0 : Fin (d+B.arity+1)))).subst
      (Slot.cons x s) = _
    rw [Term.subst,Term.weaken,Term.subst_rename]
    rfl

private theorem openAnswer (B : Receiver d) {s : Subst (d+B.arity) (d+n)}
    (hs : Fixed s) (i : Index d B.index.isSome n)
    (a : Method d B.index.isSome (depth B.arity B.index.isSome)) :
    (answer (catalog ds) B a).subst (extend s i) =
      resultType (catalog ds) none (B.head.subst s) (extend s i) a.result := by
  have sub : (underMethodIndex (d := d) B.index.isSome B.head).subst (extend s i) =
      B.head.subst s := by
    generalize B.index.isSome = b at i
    cases i with
    | none => rfl
    | atTerm x =>
      change B.head.weaken.subst (Slot.cons x s) = _
      rw [Term.weaken,Term.subst_rename]
      rfl
  rw [answer,resultType_subst (extended_fixed hs i),sub]
  rfl

theorem receiverSlot (hb : Block.codata B ∈ ds) (graph : ReceiverGraph M B)
    (g : ∃ P, Top M (n := 0) (receiverType B) P) :
    Comp M (n := 0) B.key.term (receiverType B) := by
  have short (j : Nat) : Short (program ds) B.key.level j := by
    intro D h
    rw [receiver_rigid M.load hb] at h
    contradiction
  rw [receiverEq] at g ⊢
  refine introParams M _ _ B.key g (fun j _ => short j) ?_
  intro n s hs h _
  have sn := (h.prefix B.key (short _)).sn
  obtain ⟨p,i,hp,hc,hi,rfl⟩ := openFormals hs h
  obtain ⟨P,gp⟩ := graph p hp hc i hi
  rw [← openDomain,domainApply (extended_fixed hp i)] at gp
  exact enter sn gp

theorem observerSlot (hb : Block.codata B ∈ ds) (body : ReceiverBodies M B)
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)} (hm : m ∈ B.methods)
    (g : ∃ P, Top M (n := 0) (observerType (catalog ds) B m) P) :
    Comp M (n := 0) m.key.term (observerType (catalog ds) B m) := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  have mem : (m,j) ∈ B.methods.zipIdx := List.mem_zipIdx_iff_getElem?.mpr hj
  obtain ⟨D,_,hit,_,_,grades,_⟩ := lookup_method M.load hb mem
  have short : Short (program ds) m.key.level (depth B.arity B.index.isSome) := by
    intro E h
    rw [hit] at h
    cases h
    simp [grades,observerGrades]
  rw [observerEq] at g ⊢
  refine introParams M _ _ m.key g (fun _ h E e => Nat.le_trans (Nat.le_of_lt h) (short E e)) ?_
  intro n s hs h gt
  rw [Term.subst,Term.subst_weaken] at gt ⊢
  refine introAction gt (h.prefix m.key short).sn ?_
  intro k r hr x hx _
  rw [Term.rename_subst] at hx
  rw [manyMove,valuesMove,Key.term,Term.rename,hr.fixed,Term.rename_weaken,
    Term.instantiate_weaken,Term.rename_subst]
  obtain ⟨p,i,hp,hc,hi,e⟩ := openFormals (fixedMove hs hr) (h.move hr)
  rw [e,openDomain] at hx
  rw [e,openAnswer B hp,many,openValues]
  exact body.observe p hp hc i hi m hm x hx

theorem rollSlot (hb : Block.codata B ∈ ds) (body : ReceiverBodies M B)
    (g : ∃ P, Top M (n := 0) (rollType (catalog ds) B) P) :
    Comp M (n := 0) B.roll.term (rollType (catalog ds) B) := by
  have miss := rollRigid M.load hb
  rw [rollEq] at g ⊢
  refine introParams M _ _ B.roll g (by intro _ _ D e; rw [miss] at e; contradiction) ?_
  intro n s hs h gt
  have sn : HeadSN (program ds) (many .zero B.roll.term ((formals B.params B.index).values s)) := by
    refine rigidArgs miss ?_
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact h.sn a ha
  refine methodFold B.methods .one (answer (catalog ds) B) (domain B) sn gt ?_
  intro m r hr fs gs alts _
  rw [manyMove,valuesMove,Key.term,Term.rename,hr.fixed]
  obtain ⟨p,i,hp,hc,hi,e⟩ := openFormals (fixedMove hs hr) (h.move hr)
  rw [e,openDomain,many,openValues,← Dispatch.append]
  refine body.roll p hp hc i hi fs gs ?_
  intro a j hj
  have h := alts a j hj
  rw [e,openAnswer B hp] at h
  exact h

end Linea.Core.Mixed.Marked
