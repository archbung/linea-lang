import Linea.Core.Extension

/-! Type generation commutes with insertion. This discharges the lookup
premise of typing transport for the actual extended signature. -/
namespace Linea.Core
open Dispatch
variable {d e k n : Nat} {b : Bool} (h : d ≤ e)

theorem Subst.grow_lift (s : Subst (d+k) (d+n)) :
    grow (n := k+1) (m := n+1) h (lift s) = lift (grow h s) := by
  funext i
  cases i using Slot.cases (d := e) (n := k+1) with
  | g i =>
    exact (preserves_grow (n := k+1) (m := n+1) h (lift s) i).trans
      ((preserves_grow h s).lift i).symm
  | l i =>
    rw [grow,ofLocals_loc]
    cases i using Fin.cases with
    | zero => exact Term.grow_loc (n := n+1) h 0
    | succ i =>
      change (s (Slot.loc i)).weaken.grow (n := n+1) h = (grow h s (Slot.loc i)).weaken
      rw [Term.grow_weaken,grow,ofLocals_loc]

theorem Subst.grow_id :
    grow (n := k) (m := k) h Term.var = Term.var := by
  funext i
  cases i using Slot.cases (d := e) (n := k) with
  | g i => exact preserves_grow h Term.var i
  | l i => rw [grow,ofLocals_loc]; exact Term.grow_loc h i

theorem Parameters.grow_bind (p : Parameters d k) (t : Term (d+k)) :
    (p.bind t).grow (n := 0) h = (p.grow h).bind (t.grow h) := by
  induction p with
  | nil => rfl
  | snoc p a ih => rw [bind,ih,Term.grow_pi,grow,bind]

theorem Parameters.grow_apply (p : Parameters d k) (f : Term (d+n)) (u : Fin k → Term (d+n)) :
    (p.applyTo f u).grow h = (p.grow h).applyTo (f.grow h) (fun i => (u i).grow h) := by
  induction p with
  | nil => rfl
  | snoc p a ih => rw [applyTo,Term.grow_app,ih,grow,applyTo]

theorem Fields.grow_ctor (fs : Fields d b k) (f : Term (d+k)) :
    (fs.ctor f).grow h = (fs.grow h).ctor (f.grow h) := by
  induction fs with
  | result i => rw [ctor,grow_index h i f Subst.preserves_id,Subst.grow_id,grow,ctor]
  | field _ _ _ ih => rw [ctor,Term.grow_pi,ih,Term.grow_weaken,grow,ctor]
  | child _ i _ ih =>
    rw [ctor,Term.grow_pi,ih,Term.grow_weaken,grow_index h i f Subst.preserves_id,
      Subst.grow_id,grow,ctor]

theorem Family.grow_method {D : Family d} {E : Family e} (l : E.live = D.live)
    (fs : Fields d b k) (f P c : Term (d+n)) {s : Subst (d+k) (d+n)} (p : Fixed s) :
    (D.method f P c s fs).grow h =
      E.method (f.grow h) (P.grow h) (c.grow h) (Subst.grow h s) (fs.grow h) := by
  induction fs generalizing n with
  | result i => rw [method,Term.grow_app,grow_index h i P p,Fields.grow,method]
  | field _ _ _ ih | child _ _ _ ih =>
    simp only [method,Term.grow_pi,Term.grow_app,Term.grow_weaken,Term.grow_subst h p,
      ih _ _ _ p.lift,Subst.grow_lift,Fields.grow,fieldGrade,l,grow_index h _ _ p]
    all_goals rfl

theorem Family.grow_head (D : Family d) (a : Key d) :
    (D.head a).grow h = (D.params.grow h).applyTo (a.grow h).term (fun i => .var (Slot.loc i)) := by
  simp only [head,Parameters.grow_apply,Key.grow_term,Term.grow_loc]

theorem Family.grow_result (D : Family d) (P : Term (d+n))
    {s : Subst (d+D.arity) (d+n)} (p : Fixed s) :
    (D.result s P).grow h = resultAt D.scrut (((D.head D.key).grow h).subst (Subst.grow h s))
      (P.grow h) (Subst.grow h s) (D.index.map (Term.grow h)) := by
  rw [result_eq]
  cases D.index <;> simp only [resultAt,Term.grow_pi,Term.grow_app,Term.grow_weaken,
    Term.grow_subst h p,Option.map_none,Option.map_some] <;>
    simp only [Term.grow,← Ren.lift_extend,Term.rename_weaken,Term.rename] <;> rfl

theorem Family.grow_methods (D : Family d) :
    ∃ g : D.Ctor → (D.grow h).Ctor, (D.grow h).ctors = D.ctors.map g ∧
      ∀ (cs : List D.Ctor) {s : Subst (d+D.arity) (d+n)} (P : Term (d+n)), Fixed s →
        (D.methods s P cs).grow h =
        ((D.grow h).methods (n := n) (fun i =>
          (Subst.grow h s) (i.cast (by
            cases D with | mk _ _ _ ix _ _ _ _ more => cases ix <;> rfl))) (P.grow h) (cs.map g)) := by
  have l : (D.grow h).live = D.live := by
    cases D with | mk _ _ _ i _ _ _ _ more => cases i <;> rfl
  have q : (D.grow h).scrut = D.scrut := by rw [scrut,l]; rfl
  have mg := method_grow h D
  cases D with
  | mk key k a i u ct r live more =>
    cases i <;> refine ⟨Constructor.grow h,rfl,?_⟩ <;> intro cs s P p <;> induction cs with
    | nil =>
      rw (config := {transparency := .default}) [methods,grow_result h _ _ p,methods,result_eq,q,grow_head]
      rfl
    | cons c cs ih =>
      rw (config := {transparency := .default}) [methods,Term.grow_pi,Term.grow_weaken,ih,methods,mg,
        grow_method h l _ _ _ _ p,Term.grow_subst h p,Term.grow_subst h p,grow_head,grow_head]
      rfl

theorem Family.grow_eliminator (D : Family d) :
    D.eliminatorType.grow (n := 0) h = (D.grow h).eliminatorType := by
  obtain ⟨g,r,t⟩ := grow_methods (n := D.arity+1) h D
  have w := t D.ctors (.var 0) Ren.fixed_succ.images
  rw [← r] at w
  have eq : Subst.grow (n := D.arity) (m := D.arity+1) h (fun i => .var i.succ) =
      fun i => .var i.succ := by
    funext j
    cases j using Slot.cases (d := e) (n := D.arity) with
    | l i =>
      rw [Subst.grow,Subst.ofLocals_loc]
      exact Term.grow_loc h i.succ
    | g i =>
      rw [Subst.grow,Subst.ofLocals,Slot.split_decl,Slot.decl_succ]
      rfl
  rw [eq] at w
  rw [eliminatorType,Parameters.grow_bind,Term.grow_pi,w]
  cases D with
  | mk key k a i u ct r live more =>
    cases i <;> simp only [motive,Term.grow_pi,Term.grow_app,Term.grow_weaken,grow_head,
      grow,eliminatorType] <;> rfl

theorem Family.grow_entries (D : Family d) :
    (D.grow h).entries = D.entries.map (fun a => (a.1.grow h,a.2.grow (n := 0) h)) := by
  rw [entries,entries,List.map_append,grow_rules,List.map_map]
  congr 1
  rotate_left
  · rw [List.map_map]
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,Rule.entry,Rule.grow_scheme,Family.grow_eliminator]
    rfl
  cases D with
  | mk key k a i u cs r live more =>
    cases i <;>
      simp only [grow,List.map_cons,List.map_map,
        Function.comp_def,familyType,Parameters.grow_bind,Term.grow_pi,constructorType,
        constructorBody,Fields.grow_ctor,grow_head,Constructor.grow] <;> rfl

end Linea.Core
