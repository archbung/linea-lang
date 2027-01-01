import Linea.Core.Mixed.GraphOperations
import Linea.Core.Mixed.Prefix
import Linea.Core.Semantics.Extension

/-! Stability of raw operation graphs. Recompilation keeps the old
arms, and each finite approximation agrees at the old levels. The
limit therefore agrees on all tokens, including non-arrow marks. -/
namespace Linea.Core.Mixed.Graph
open Semantics Domain Operations
variable {d e n : Nat} (h : d ≤ e)

def Agree (w v : D) := ∀ j : Fin d, project (j.castLE h).val v = project j.val w

/-- The only compatibility premise on supplied codes concerns the old
family and receiver slots. The operations themselves are constructed. -/
def typeLevel : Block d → Fin d
  | .data a => a.family.key.level
  | .codata B => B.key.level

def CodesAgree (ds : Library d) (A : Val d) (C : Val e) :=
  ∀ b ∈ ds, C ((typeLevel b).castLE h) = A (typeLevel b)

variable {p : Program d} {q : Program e} {w v : D} {A : Val d} {C : Val e}

theorem response_grow (fresh : ∀ r ∈ q, d ≤ r.key.val) (hw : Agree h w v)
    (m i : Fin d) (args : D) :
    response (grow h p ++ q) (m.castLE h) (i.castLE h) v args =
      response p m i w args := by
  rw [response,lookup_grow h _ _ fresh,response]
  cases Mixed.lookup p m with
  | none => rfl
  | some r =>
    rw [Option.map_some,Option.bind_some,select_grow,Option.bind_some]
    cases select r i with
    | none => rfl
    | some a =>
      change den (a.body.grow h) (environment (a.grow h) v args) = den a.body _
      erw [GraphExtend.term h a.body]
      apply congrArg (den a.body)
      funext j
      cases j using Slot.cases (d := d) (n := a.arity) with
      | g k =>
        simp only [GraphExtend.restrict,Ren.extend,Slot.split_decl,environment,Arm.grow]
        exact hw k
      | l k =>
        simp only [GraphExtend.restrict,Ren.extend,Slot.split_loc,environment,Arm.grow] <;> rfl

theorem introduce_grow (fresh : ∀ r ∈ q, d ≤ r.key.val) (hw : Agree h w v)
    (B : Receiver d) (i : Intro d) :
    introduce (grow h p ++ q) (B.grow h) (i.grow h) v = introduce p B i w := by
  have grades : introGrades (B.grow h) = introGrades B := by
    obtain ⟨_,_,_,_,idx,_,_,_,_⟩ := B
    cases idx <;> simp only [Receiver.grow,introGrades,List.length_map] <;> rfl
  rw [introduce,grades,introduce]
  apply congrArg (bundle _)
  funext args
  obtain ⟨_,_,_,_,idx,_,_,_,_⟩ := B
  cases idx <;> simp only [Receiver.grow,results,List.map_map,Function.comp_def,Method.grow,
    Intro.grow,Key.grow,response_grow h fresh hw] <;> rfl

private theorem ctor_grow {k : Nat} {b : Bool} (cs : List (Constructor d b k))
    (c : Constructor d b k) :
    bundle (Dispatch.fieldGrades (c.grow h).fields).length
        (make (c.grow h).fields ((cs.map (Constructor.grow h)).findIdx
          (fun a => a.key.level.val == (c.grow h).key.level.val))) =
    bundle (Dispatch.fieldGrades c.fields).length
        (make c.fields (cs.findIdx (fun a => a.key.level.val == c.key.level.val))) := by
  simp only [Constructor.grow,Key.grow,Fin.val_castLE,Dispatch.grow_grades,
    GraphExtend.makeGrow,GraphExtend.posGrow]

private theorem block_grow (fresh : ∀ r ∈ q, d ≤ r.key.val) (hw : Agree h w v)
    (b : Block d) (hc : C ((typeLevel b).castLE h) = A (typeLevel b)) :
    (block (grow h p ++ q) (b.grow h)).map (fun a => a.2 C v) =
      (block p b).map (fun a => a.2 A w) := by
  cases b with
  | data a =>
    simp only [block,Block.grow,Instance.grow,List.map_cons,List.map_append,List.map_map,
      Function.comp_def,Family.grow_rules,Rule.grow,GraphExtend.elimGrow]
    obtain ⟨_,⟨_,_,_,idx,_,_,_,_,_⟩⟩ := a
    cases idx <;> simp only [Family.grow,Key.grow,List.map_map,Function.comp_def,ctor,
      pos,ctor_grow h,typeLevel] at hc ⊢ <;> rw [hc] <;> rfl
  | codata B =>
    have obs (j : Nat) : observer (B.grow h) j = observer B j := by
      obtain ⟨_,_,_,_,idx,_,_,_,_⟩ := B
      cases idx <;> rfl
    have storeEq : roll (B.grow h) = roll B := by
      obtain ⟨_,_,_,_,idx,_,_,_,_⟩ := B
      cases idx <;> simp only [roll,Receiver.grow,List.length_map] <;> rfl
    have is : (B.grow h).intros = B.intros.map (Intro.grow h) := by
      obtain ⟨_,_,_,_,idx,_,_,_,_⟩ := B
      cases idx <;> rfl
    simp only [block,Block.grow,List.map_cons,List.map_append,List.map_map,
      Function.comp_def,obs,storeEq,is,introduce_grow h fresh hw]
    obtain ⟨_,_,_,_,idx,_,_,_,_⟩ := B
    cases idx <;> simp only [Receiver.grow,Key.grow,List.zipIdx_map,List.map_map,
      Function.comp_def,Prod.map,id_eq,typeLevel] at hc ⊢ <;> rw [hc] <;> rfl

variable {ds : Library d} {es : Library e}

theorem update_agree (old : load ds = true) (full : load (relocate h ds ++ es) = true)
    (hc : CodesAgree h ds A C) (hw : Agree h w v) :
    Agree h (update ds A w) (update (relocate h ds ++ es) C v) := by
  obtain ⟨q,eq,fresh⟩ := prefix_program h old full
  let xs := (slots ds).map fun a => a.2 A w
  let ys := (es.flatMap (block (grow h (program ds) ++ q))).map fun a => a.2 C v
  have len : xs.length = d := by
    have n := congrArg List.length (levels old)
    simpa only [xs,List.length_map,List.length_range] using n
  have cut : update (relocate h ds ++ es) C v = pack (xs ++ ys) := by
    rw [update,slots,eq,List.flatMap_append,List.map_append]
    apply congrArg pack
    apply congrArg (· ++ ys)
    simp only [xs,slots,relocate,List.flatMap_map,List.map_flatMap]
    have congrFlat {α β : Type} (l : List α) (f g : α → List β)
        (same : ∀ b ∈ l, f b = g b) : l.flatMap f = l.flatMap g := by
      induction l with
      | nil => rfl
      | cons a as ih =>
        rw [List.forall_mem_cons] at same
        rw [List.flatMap_cons,List.flatMap_cons,same.1,ih same.2]
    exact congrFlat ds _ _ fun b hb => block_grow h fresh hw b (hc b hb)
  intro j
  rw [cut]
  have hj : j.val < xs.length := by rw [len]; exact j.isLt
  change project j.val (pack (xs ++ ys)) = project j.val (pack xs)
  rw [project_pack (List.getElem?_eq_getElem hj)]
  apply project_pack
  rw [List.getElem?_append_left hj,List.getElem?_eq_getElem hj]

theorem stage_agree (old : load ds = true) (full : load (relocate h ds ++ es) = true)
    (hc : CodesAgree h ds A C) (k : Nat) :
    Agree h (stage (update ds A) k) (stage (update (relocate h ds ++ es) C) k) := by
  induction k with
  | zero => exact fun _ => rfl
  | succ _ ih => exact update_agree h old full hc ih

theorem globals_grow (old : load ds = true) (full : load (relocate h ds ++ es) = true)
    (hc : CodesAgree h ds A C) (j : Fin d) :
    globals (relocate h ds ++ es) C (j.castLE h) = globals ds A j := by
  funext t
  apply propext
  rw [globals,globals,project_limit,project_limit]
  exact exists_congr fun k => iff_of_eq (congrFun (stage_agree h old full hc k j) t)

theorem open_term (old : load ds = true) (full : load (relocate h ds ++ es) = true)
    (hc : CodesAgree h ds A C) (t : Term (d+n)) (locals : Val n) :
    den (t.grow h) (Slot.split locals (globals (relocate h ds ++ es) C)) =
      den t (Slot.split locals (globals ds A)) := by
  rw [GraphExtend.term]
  apply congrArg (den t)
  funext i
  cases i using Slot.cases (d := d) (n := n) with
  | l j => rw [GraphExtend.restrict,Ren.extend,Slot.split_loc,Slot.split_loc,Slot.split_loc]
  | g j =>
    rw [GraphExtend.restrict,Ren.extend,Slot.split_decl,Slot.split_decl,Slot.split_decl]
    exact globals_grow h old full hc j

end Linea.Core.Mixed.Graph
