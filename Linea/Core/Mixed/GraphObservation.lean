import Linea.Core.Mixed.GraphOperations
import Linea.Core.Mixed.MapGraphAction

/-! The two observation equations at the generated slots. Arguments may
denote arbitrary graphs and erased observer arguments may disagree with
the producer. The intro equation also identifies the emitted mapper's
action, including the original requests and replies. -/
namespace Linea.Core.Mixed.Graph
open Semantics Domain Operations
open Dispatch (Args applyArgs arg parameters)
variable {d n : Nat} {ds : Library d} {codes : Val d} {e : Val (d+n)}
  {B : Receiver d} {i : Intro d}
  {m : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
  {xs ys : Args (d+n)}

theorem observe (ok : load ds = true) (pin : Pinned ds codes e)
    (hb : Block.codata B ∈ ds) (hm : m ∈ B.methods.zipIdx)
    (hx : xs.map Prod.fst = observerGrades B) (z : Term (d+n)) :
    den (.app m.1.grade (applyArgs m.1.key.term xs) z) e =
      project m.2 (L (den z e)) := by
  have len : (observerGrades B).length = (vals e xs).length := by
    rw [← hx,vals,List.length_map,List.length_map]
  rw [den,feedArgs,Key.term,den,pin,get_observer ok hb hm,observer,len,discarded]
  exact beta (project_cont m.2 Cont.id.l) _

theorem feed_roll (B : Receiver d) (ys : List D) (hy : ys.length = (rollGrades B).length) :
    feed (roll B) ys = store (pack (ys.drop (observerGrades B).length)) := by
  simp only [rollGrades,List.length_append,List.length_replicate] at hy
  rw [roll,skip _ _ (by omega)]
  have h := bundled (ys.drop (observerGrades B).length) (store_cont Cont.id)
  rw [List.length_drop,hy,Nat.add_sub_cancel_left] at h
  exact h

theorem observe_roll (ok : load ds = true) (pin : Pinned ds codes e)
    (hb : Block.codata B ∈ ds) (hm : m ∈ B.methods.zipIdx)
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = rollGrades B) :
    den (.app m.1.grade (applyArgs m.1.key.term xs) (applyArgs B.roll.term ys)) e =
      den (arg ys ((observerGrades B).length+m.2)) e := by
  have len : (vals e ys).length = (rollGrades B).length := by
    rw [← hy,vals,List.length_map,List.length_map]
  rw [observe ok pin hb hm hx,feedArgs,Key.term,den,pin,get_roll ok hb,feed_roll B _ len]
  change project _ (pack _) = _
  apply project_pack
  have lt : (observerGrades B).length+m.2 < ys.length := by
    have bound := List.snd_lt_of_mem_zipIdx hm
    simp only [vals,List.length_map,rollGrades,List.length_append,List.length_replicate] at len
    omega
  rw [List.getElem?_drop,vals,List.getElem?_map,arg,List.getElem?_eq_getElem lt]
  rfl

theorem feed_intro (p : Program d) (B : Receiver d) (i : Intro d) (world : D)
    (ys : List D) (hy : ys.length = (introGrades B).length) :
    feed (introduce p B i world) ys = results p B i world (pack ys) := by
  rw [introduce,← hy]
  exact bundled ys (results_cont _ _ _ (.cst _) .id)

private def dummy (n : Nat) (gs : List Grade) : Args n :=
  gs.map fun q => (q,.univ 0)

private theorem dummy_grades (n : Nat) (gs : List Grade) :
    (dummy n gs).map Prod.fst = gs := by
  simp [dummy,Function.comp_def]

private theorem response_eq (pin : Pinned ds codes e) {a : Arm d} {r : Code d}
    {j k : Fin d} (hr : Mixed.lookup (program ds) j = some r) (ha : select r k = some a)
    (hy : ys.map Prod.fst = a.grades) (len : a.arity = r.grades.length+a.grades.length) :
    response (program ds) j k (limit (update ds codes)) (pack (vals e ys)) =
      den (a.run (dummy (d+n) r.grades) ys) e := by
  rw [response,hr,Option.bind_some,ha,Arm.run,Operations.subst]
  apply congrArg (den a.body)
  funext l
  cases l using Slot.cases (d := d) (n := a.arity) with
  | g u =>
    rw [environment,Slot.split_decl,parameters,Subst.preserves_ofLocals _ _ u]
    exact (pin u).symm
  | l u =>
    rw [environment,Slot.split_loc,parameters,Subst.ofLocals_loc,arg]
    have hl : (dummy (d+n) r.grades).length = r.grades.length := by simp [dummy]
    have yl : ys.length = a.grades.length := by rw [← hy,List.length_map]
    split
    · rename_i hu
      rw [List.getElem?_append_right (by omega),hl,
        show a.arity-1-u.val-r.grades.length = a.grades.length-1-u.val by omega,
        List.getElem?_eq_getElem (by omega)]
      apply project_pack
      rw [vals,List.getElem?_map,List.getElem?_eq_getElem (by omega)]
      rfl
    · rename_i hu
      rw [List.getElem?_append_left (by omega),dummy,List.getElem?_map,
        List.getElem?_eq_getElem (by omega)]
      rfl

theorem observe_intro (ok : load ds = true) (pin : Pinned ds codes e)
    (hb : Block.codata B ∈ ds) (hm : m ∈ B.methods.zipIdx) (hi : i ∈ B.intros)
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = introGrades B)
    {t : Term (d+(depth B.arity B.index.isSome+3))}
    (ht : template (catalog ds) B m.1.result i = some t) :
    den (.app m.1.grade (applyArgs m.1.key.term xs) (applyArgs i.key.term ys)) e =
      den (introContract B m.2 i t ys) e := by
  have len : (vals e ys).length = (introGrades B).length := by
    rw [← hy,vals,List.length_map,List.length_map]
  rw [observe ok pin hb hm hx,feedArgs,Key.term,den,pin,get_intro ok hb hi,feed_intro _ _ _ _ _ len]
  have get := List.mem_zipIdx_iff_getElem?.mp hm
  unfold results
  change project m.2 (pack _) = _
  refine (project_pack (by rw [List.getElem?_map,get]; rfl)).trans ?_
  obtain ⟨r,_,hr,_,_,hg,_,arms⟩ := lookup_method ok hb hm
  obtain ⟨u,hu,ha⟩ := arms i hi
  rw [ht] at hu
  cases hu
  have arity : (introArm B m.2 i t).arity =
      r.grades.length + (introArm B m.2 i t).grades.length := by
    rw [hg]
    exact List.length_append
  dsimp only
  rw [response_eq pin hr ha hy arity,run_introArm B _ _ _ _ _ ((dummy_grades _ _).trans hg) hy]

def producerEnv (B : Receiver d) (ys : Args (d+n)) (e : Val (d+n)) :
    Val (d+depth B.arity B.index.isSome) :=
  fun j => den (parameters (d := d) (depth B.arity B.index.isSome)
    (ys.take B.arity ++ currentIndex B ys) j) e

private theorem den_cons {k : Nat} (u : Term n) (s : Subst k n) (e : Val n) :
    (fun j => den (Slot.cons u s j) e) = push (fun j => den (s j) e) (den u e) := by
  funext j
  cases j using Fin.cases <;> rfl

/-- Only globals are fixed. In particular all payloads, methods and
request arguments in the open producer can be partial. -/
theorem observe_action (ok : load ds = true) (pin : Pinned ds codes e)
    (hb : Block.codata B ∈ ds) (hm : m ∈ B.methods.zipIdx) (hi : i ∈ B.intros)
    (hx : xs.map Prod.fst = observerGrades B) (hy : ys.map Prod.fst = introGrades B) :
    den (.app m.1.grade (applyArgs m.1.key.term xs) (applyArgs i.key.term ys)) e =
      MapGraph.act (catalog ds) i.level m.1.result (producerEnv B ys e)
        (den (arg ys B.arity) e) (den (callback B i ys) e) (den (offer B m.2 ys) e) := by
  obtain ⟨t,ht,_⟩ := observe_intro_loaded ok hb hm hi hx hy
  have pp : Pinned ds codes (producerEnv B ys e) := by
    intro j
    rw [producerEnv,parameters,Subst.preserves_ofLocals _ _ j]
    exact pin j
  rw [observe_intro ok pin hb hm hi hx hy ht,introContract,applyTemplate]
  erw [Operations.subst,den_cons,den_cons,den_cons]
  exact MapGraph.template_eq (receiver_formed ok hb).1 (List.fst_mem_of_mem_zipIdx hm) hi
    ht (pp.data ok) _ _ _

end Linea.Core.Mixed.Graph
