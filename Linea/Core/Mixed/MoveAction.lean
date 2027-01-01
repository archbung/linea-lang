import Linea.Core.Mixed.MoveMark
import Linea.Core.Mixed.Move
import Linea.Core.GrowDispatch
import Linea.Core.GrowTypes

/-! Successful map generation survives insertion of a new block
between the declarations and the locals. In `action_grow`, only
existing successful lookups have to survive the longer catalog. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d e n k : Nat} {b c : Bool} (h : d ≤ e)

private theorem fresh :
    (Term.var (0 : Fin (d+n+1))).grow (n := n+1) h = .var 0 :=
  Term.grow_loc (n := n+1) h 0

private theorem weakenFixed {s : Subst (d+k) (d+n)} (p : Fixed s) :
    Fixed (m := n+1) (fun i => (s i).weaken) := by
  intro j
  dsimp only
  rw [p j, Slot.decl_succ]
  rfl

private theorem growWeaken (s : Subst (d+k) (d+n)) :
    Subst.grow (m := n+1) h (fun i => (s i).weaken) =
      fun i => (Subst.grow h s i).weaken := by
  funext i
  cases i using Slot.cases (d := e) (n := k) with
  | l i => rw [Subst.grow, Subst.ofLocals_loc, Term.grow_weaken, Subst.grow, Subst.ofLocals_loc]
  | g j =>
    rw [Subst.preserves_grow (m := n+1) h _ j, Subst.preserves_grow h s j, Slot.decl_succ]
    rfl

theorem replyType_grow (r : Reply d b k) {s : Subst (d+k) (d+n)} (p : Fixed s)
    (S : Term (d+n)) :
    (replyType r s S).grow h = replyType (r.grow h) (Subst.grow h s) (S.grow h) := by
  induction r generalizing n with
  | direct i => exact grow_index h i S p
  | bind q a rest ih =>
    rw [replyType, Term.grow_pi, Term.grow_subst h p, ih p.lift,
      Subst.grow_lift, Term.grow_weaken, Reply.grow, replyType]

theorem replyAction_grow (r : Reply d b k) {s : Subst (d+k) (d+n)} (p : Fixed s)
    (g x : Term (d+n)) :
    (replyAction r s g x).grow h =
      replyAction (r.grow h) (Subst.grow h s) (g.grow h) (x.grow h) := by
  induction r generalizing n with
  | direct i => rw [replyAction, Term.grow_app, grow_index h i g p, Reply.grow, replyAction]
  | bind q a rest ih =>
    simp only [replyAction, Term.grow_lam, Term.grow_subst h p, ih p.lift,
      Term.grow_app, Term.grow_weaken, Subst.grow_lift, fresh, Reply.grow]

theorem rowAction_grow (row : ResponseRow d c b k) {s : Subst (d+k) (d+n)} (p : Fixed s)
    (S g ctor : Term (d+n)) :
    (rowAction row s S g ctor).grow h =
      rowAction (row.grow h) (Subst.grow h s) (S.grow h) (g.grow h) (ctor.grow h) := by
  induction row generalizing n with
  | result i => rfl
  | field q a rest ih =>
    simp only [rowAction, Term.grow_lam, Term.grow_subst h p, ih p.lift,
      Term.grow_app, Term.grow_weaken, Subst.grow_lift, fresh, ResponseRow.grow]
  | child q r rest ih =>
    simp only [rowAction, Term.grow_lam, replyType_grow h r p, ih p.lift,
      Term.grow_app, replyAction_grow h r (weakenFixed p), growWeaken,
      Term.grow_weaken, Subst.grow_lift, fresh, ResponseRow.grow]

theorem Layer.actuals_grow (L : Layer d k) {s : Subst (d+k) (d+n)} (p : Fixed s)
    (X : Term (d+n)) :
    argsGrow h (L.actuals s X) = (L.grow h).actuals (Subst.grow h s) (X.grow h) := by
  simp only [Layer.grow, Layer.actuals, argsGrow, List.map_append, List.map_cons, List.map_nil,
    List.map_take, List.map_drop, List.map_map, Function.comp_def, Term.grow_subst h p]

/-- Transport the two constructor lists separately. Only the source
row supplies a method domain. Only the target supplies its new head. -/
private theorem moveMethods {carrier : Nat} {D T : Family d} {E U : Family e}
    {src dst : Args (d+n)} {S g : Term (d+n)}
    (source : D.Ctor → E.Ctor) (target : T.Ctor → U.Ctor)
    (key : ∀ t, (target t).key = t.key.grow h)
    (marked : ∀ c row, mark b carrier D c = some row →
      ∃ row', mark b carrier E (source c) = some row' ∧
        ∀ f, (rowAction row (parameters D.arity src) S g f).grow h =
          rowAction row' (parameters E.arity (argsGrow h src)) (S.grow h) (g.grow h) (f.grow h))
    {cs : List D.Ctor} {ts : List T.Ctor} {f t : Term (d+n)}
    (ok : methodActions b carrier D T (parameters D.arity src) dst S g cs ts f = some t) :
    methodActions b carrier E U (parameters E.arity (argsGrow h src)) (argsGrow h dst)
      (S.grow h) (g.grow h) (cs.map source) (ts.map target) (f.grow h) = some (t.grow h) := by
  induction cs generalizing ts f with
  | nil =>
    cases ts with
    | nil => cases ok; rfl
    | cons => contradiction
  | cons c cs ih =>
    cases ts with
    | nil => contradiction
    | cons a ts =>
      rw [methodActions] at ok
      obtain ⟨row,hr,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨row',hr',eq⟩ := marked c row hr
      have step := ih rest
      rw [Term.grow_app, eq, grow_args, Key.grow_term] at step
      simp only [List.map_cons, methodActions, hr', Option.bind_eq_bind, Option.bind_some, key]
      exact step

private theorem parameterRow_grow (row : ResponseRow d c b k) (src : Args (d+n))
    (S g f : Term (d+n)) :
    (rowAction row (parameters k src) S g f).grow h =
      rowAction (row.grow h) (parameters k (argsGrow h src)) (S.grow h) (g.grow h) (f.grow h) := by
  have fixed : Fixed (parameters (d := d) k src) := Subst.preserves_ofLocals _ _
  rw [rowAction_grow h row fixed, grow_parameters]

private theorem methodActions_grow {carrier : Nat} {D T : Family d} {src dst : Args (d+n)}
    {S g f t : Term (d+n)}
    (ok : methodActions b carrier D T (parameters D.arity src) dst S g
      D.ctors T.ctors f = some t) :
    methodActions b carrier (D.grow h) (T.grow h)
      (parameters (D.grow h).arity (argsGrow h src)) (argsGrow h dst) (S.grow h) (g.grow h)
      (D.grow h).ctors (T.grow h).ctors (f.grow h) = some (t.grow h) := by
  obtain ⟨target,ctors,key⟩ : ∃ target : T.Ctor → (T.grow h).Ctor,
      (T.grow h).ctors = T.ctors.map target ∧ ∀ t, (target t).key = t.key.grow h := by
    obtain ⟨_,_,_,i,_,_,_,_,_⟩ := T
    cases i <;> exact ⟨Constructor.grow h,rfl,fun _ => rfl⟩
  rw [ctors]
  obtain ⟨a,k,ps,i,u,cs,elim,l,more⟩ := D
  cases i
  · refine moveMethods h (E := (Family.mk a k ps none u cs elim l more).grow h)
      (Constructor.grow h) target key ?_ ok
    intro c row hr
    exact ⟨_,mark_grow_none h hr,parameterRow_grow h row src S g⟩
  · rename_i i
    refine moveMethods h (E := (Family.mk a k ps (some i) u cs elim l more).grow h)
      (Constructor.grow h) target key ?_ ok
    intro c row hr
    exact ⟨_,mark_grow_some h hr,parameterRow_grow h row src S g⟩

private theorem growKey (D : Family d) : (D.grow h).key = D.key.grow h := by
  obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
  cases i <;> rfl

private theorem growLevel (D : Family d) : (D.grow h).universeLevel = D.universeLevel := by
  obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
  cases i <;> rfl

private theorem layerAction_grow (cat : Catalog d) (extra : Catalog e) (v : Nat)
    (L : Layer d k) (s : Subst (d+k) (d+n)) (p : Fixed s) (S R g x t : Term (d+n))
    (ok : layerAction b cat v L s S R g x = some t) :
    layerAction b (cat.map (Instance.grow h) ++ extra) v (L.grow h) (Subst.grow h s)
      (S.grow h) (R.grow h) (g.grow h) (x.grow h) = some (t.grow h) := by
  unfold layerAction at ok
  obtain ⟨D,hd,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨T,ht,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨f,hf,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have methods := methodActions_grow h hf
  have src : (L.grow h).source v = L.source v := rfl
  have dst : (L.grow h).target = L.target := rfl
  have slot : (L.grow h).carrier = L.carrier := rfl
  simp only [layerAction, src, dst, slot, resolve_grow h cat extra _ hd,
    resolve_grow h cat extra _ ht, Option.bind_eq_bind, Option.bind_some, growLevel,
    linearMode_grow, hr, Option.map_some, ← Layer.actuals_grow h L p]
  refine Option.bind_eq_some_iff.mpr ⟨f.grow h,?_,?_⟩
  · have fixed : Fixed (parameters (d := d) D.arity (L.actuals s S)) :=
      Subst.preserves_ofLocals _ _
    rw [growKey h T]
    obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
    cases i <;>
      simp only [Family.grow, Term.grow_app, Term.grow_lam, Term.grow_weaken,
        Term.grow_subst h fixed, grow_parameters, grow_args, Key.grow_term, fresh,
        Rule.grow, Rule.key, growSlot] at methods ⊢
    · exact methods
    · rw [Term.grow_weaken (n := n+1), Term.grow_app, Term.grow_weaken,
        grow_args, Key.grow_term, fresh] at methods
      exact methods
  · simp only [Layer.grow, Term.grow_app]
    cases L.selector <;>
      simp only [Option.map_some, Option.map_none, Term.grow_app, Term.grow_subst h p] <;>
      rfl

/-- Inserting declaration slots preserves successful generation
at arbitrary open inputs with a fixed declaration prefix. -/
theorem action_grow (cat : Catalog d) (extra : Catalog e) (v : Nat)
    (res : Result d b k) (s : Subst (d+k) (d+n)) (p : Fixed s) (S R g x t : Term (d+n))
    (ok : action cat v res s S R g x = some t) :
    action (cat.map (Instance.grow h) ++ extra) v (res.grow h) (Subst.grow h s)
      (S.grow h) (R.grow h) (g.grow h) (x.grow h) = some (t.grow h) := by
  induction res generalizing n with
  | fixed => cases ok; rfl
  | direct i =>
    cases ok
    rw [Result.grow, action, Term.grow_app, grow_index h i g p]
  | layer L => exact layerAction_grow h cat extra v L s p S R g x t ok
  | request q a rest ih =>
    rw [action] at ok
    obtain ⟨body,hbody,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have step := ih _ p.lift _ _ _ _ _ hbody
    simp only [Subst.grow_lift, Term.grow_app, Term.grow_weaken, fresh] at step
    rw [Result.grow, action, step, Term.grow_lam, Term.grow_subst h p]
    rfl

end Linea.Core.Mixed
