import Linea.Core.Mixed.NormOpsDepth
import Linea.Core.Mixed.NormDeclarationsReceiver

/-! The fixed point gives ordinary answers at every reachable observation.
For roll the very same proof runs backwards on the stored alternatives. -/
namespace Linea.Core.Mixed.Marked.Ops
open Dispatch Observation
variable {d n : Nat} {ds : Library d} {M : Atoms ds} {B : Receiver d}
  {s : Subst (d+B.arity) (d+n)} {i : Index d B.index.isSome n}
  {a : Method d B.index.isSome (depth B.arity B.index.isSome)} {x : Term (d+n)}

private theorem atReceiver (read : ReceiverRead M B) (hs : Fixed s) (hp : ParamComp M B.params s)
    (hi : GoodAt M s B.index i) :
    Comp M x (applyArgs (B.head.subst s) (suffix i)) ↔ receiver (actual M) B s id (opt i) x := by
  rw [← useIndex]
  exact Comp.read (G.raise (read s hs hp _ (goodDomain hi)) (fun _ _ => trivial))

/-- The receiver graph supplies the full interpretation at each computable
index. Formation restricts every marked successor to exactly this domain. -/
private theorem answerAt (read : ReceiverRead M B) (hs : Fixed s) (hp : ParamComp M B.params s)
    (form : ResultForm (actual M) none (actualIndices M B s) (B.head.subst s) (extend s i) a.result) :
    resultAt (actual M) none (receiver (actual M) B s) (B.head.subst s) (extend s i) a.result x ↔
      Comp M x (resultType (catalog ds) none (B.head.subst s) (extend s i) a.result) := by
  rw [resultAt_ext (Y := full (actual M) (B.head.subst s)) form _ (receiverGood M.load)]
  · exact resultAt_full form
  intro m r hr j hj
  have dom : actualIndices M B (fun k => (s k).rename r) id j := by
    simp only [actualIndices,indexDomain,Term.rename_id,← Term.rename_subst] at hj ⊢
    exact hj
  have g := read _ (fixedMove hs hr) (hp.move hr) j dom
  have eq := congrArg (fun X : FamilyAt d m => X id j) (receiver_move (actual M) B s r)
  refine Eq.trans eq ?_
  unfold full
  rw [Term.rename_subst]
  funext t
  exact propext (Comp.read (G.raise g (fun _ _ => trivial))).symm

private theorem observe (hb : Block.codata B ∈ ds) (forms : Forms M B) (read : ReceiverRead M B)
    (hs : Fixed s) (hp : ParamComp M B.params s) (hi : GoodAt M s B.index i) (ha : a ∈ B.methods)
    (hx : Comp M x (applyArgs (B.head.subst s) (suffix i))) :
    Comp M (.app a.grade (applyArgs a.key.term (uniform .zero (B.params.values s) ++ suffix i)) x)
      (resultType (catalog ds) none (B.head.subst s) (extend s i) a.result) := by
  have form := forms.target hs hp hi a ha
  have obs := receiver_iff.mp ((atReceiver read hs hp hi).mp hx)
  apply (answerAt read hs hp form).mp
  refine observeSat M.load hb ha (observerPrefix B.params s i) ?_ hx.sn
    (resultAt_cand M.load form (receiverGood M.load)) ?_
  · intro z hz
    exact (List.mem_append.mp hz).elim (paramsSN hp z) (indexSN hi z)
  intro y path z root
  have out := obs.2 id LocalRen.id y (by rw [Term.rename_id]; exact path) a ha _ z root
  rw [Function.comp_id,methodSubst,renExtend s i id] at out
  simp only [Term.rename_id] at out
  exact out

/-- The roll arm selects the stored offer itself, including when it is a
neutral function. Renaming the spine renames this same offer. -/
private theorem roll (hb : Block.codata B ∈ ds) (forms : Forms M B) (read : ReceiverRead M B)
    (hs : Fixed s) (hp : ParamComp M B.params s) (hi : GoodAt M s B.index i)
    {fs : Args (d+n)} (hf : fs.map Prod.fst = List.replicate B.methods.length .one)
    (stored : ∀ m j, B.methods[j]? = some m → Comp M (arg fs j)
      (resultType (catalog ds) none (B.head.subst s) (extend s i) m.result)) :
    Comp M (applyArgs B.roll.term (uniform .zero (B.params.values s) ++ suffix i ++ fs))
      (applyArgs (B.head.subst s) (suffix i)) := by
  have miss := rollRigid M.load hb
  apply (atReceiver read hs hp hi).mpr
  apply receiver_iff.mpr
  constructor
  · refine (prefixOfArgs (l := B.roll.level) ?_ (by intro D e; rw [miss] at e; contradiction)).sn
    intro z hz
    simp only [List.mem_append] at hz
    rcases hz with (hz | hz) | hz
    · exact paramsSN hp z hz
    · exact indexSN hi z hz
    · exact slotSN (ms := B.methods) hf (fun a j h => (stored a j h).sn) z hz
  intro m r hr y path a ha xs z root
  let args := uniform .zero (B.params.values s) ++ suffix i
  have grades : (renameArgs r args).map Prod.fst = observerGrades B :=
    (renGrades args r).trans (observerPrefix B.params s i)
  have len : (renameArgs r args).length = (observerGrades B).length := by
    simpa using congrArg List.length grades
  have hy : (renameArgs r args ++ renameArgs r fs).map Prod.fst = rollGrades B := by
    rw [List.map_append,grades,renGrades,hf]
    rfl
  rw [renArgs _ _ hr,renAppend] at path
  rw [Function.comp_id,receiver_move,Term.rename_subst,(renSuffix i r).2,methodSubst,useEnv]
  have form := forms.target (fixedMove hs hr) (hp.move hr) (goodMove hi hr) a ha
  refine producerSat M.load hb ha miss (resultAt_cand M.load form (receiverGood M.load))
    path root ?_
  intro j hj ho
  refine ⟨_,observe_roll_loaded M.load hb hj ho hy,?_⟩
  rw [← len,arg_after,renArg]
  have first := forms.target hs hp hi a ha
  have v := (answerAt read hs hp first).mpr (stored a j (selected hj))
  have out := resultAt_move first (receiverGood M.load) v hr
  rw [receiver_move,Term.rename_subst,← renExtend, (renSuffix i r).2,useEnv] at out
  exact out

theorem bodies (hb : Block.codata B ∈ ds) (forms : Forms M B) (read : ReceiverRead M B) :
    ReceiverBodies M B where
  observe := fun _ hs hp _ hi _ ha _ hx => observe hb forms read hs hp hi ha hx
  roll := fun _ hs hp _ hi _ hf stored => roll hb forms read hs hp hi hf stored
  intro := by
    intro n s hs hp I hI S hS fs hf steps i hi x hx
    exact (atReceiver read hs hp hi).mpr fun l =>
      introDepth hb forms hI l ⟨hs,hp,hS,hf,steps⟩ hi hx

end Linea.Core.Mixed.Marked.Ops
