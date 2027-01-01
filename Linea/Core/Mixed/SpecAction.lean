import Linea.Core.Mixed.SpecActionArgs
import Linea.Core.Mixed.SpecMark

/-! A successful mapper specializes to the mapper generated for the
same slots at the new universe levels. See `action_map` for the result
at arbitrary open inputs and substitutions. -/
namespace Linea.Core.Mixed.Spec
open Dispatch
open Specialize (images family ctor)
variable {d k n : Nat} {b c : Bool} {f : Nat → Nat}

theorem replyType_map (f : Nat → Nat) (p : Reply d b k) (s : Subst (d+k) (d+n))
    (S : Term (d+n)) :
    (replyType p s S).levels f = replyType (reply f p) (images f s) (S.levels f) := by
  induction p generalizing n with
  | direct i => exact Specialize.applyIndex f i S s
  | bind q a rest ih =>
    rw [replyType, Term.levels, Specialize.subst, ih, Specialize.lift,
      Specialize.weaken, reply, replyType]

theorem replyAction_map (f : Nat → Nat) (p : Reply d b k) (s : Subst (d+k) (d+n))
    (g x : Term (d+n)) :
    (replyAction p s g x).levels f =
      replyAction (reply f p) (images f s) (g.levels f) (x.levels f) := by
  induction p generalizing n with
  | direct i => rw [replyAction, Term.levels, Specialize.applyIndex, reply, replyAction]
  | bind q a rest ih =>
    simp only [replyAction, Term.levels, Specialize.subst, ih, Specialize.weaken,
      Specialize.lift, reply]

theorem rowAction_map (f : Nat → Nat) (r : ResponseRow d c b k) (s : Subst (d+k) (d+n))
    (S g t : Term (d+n)) :
    (rowAction r s S g t).levels f =
      rowAction (row f r) (images f s) (S.levels f) (g.levels f) (t.levels f) := by
  induction r generalizing n with
  | result i => rfl
  | field q a rest ih =>
    simp only [rowAction, Term.levels, Specialize.subst, ih, Specialize.weaken,
      Specialize.lift, row]
  | child q p rest ih =>
    have weaken : images f (fun i => (s i).weaken) = fun i => (images f s i).weaken :=
      funext fun i => Specialize.weaken f (s i)
    simp only [rowAction, Term.levels, replyType_map, ih, replyAction_map, weaken,
      Specialize.weaken, Specialize.lift, row]

/-- The source and target can differ. Only the source row determines the
method binders. The target contributes the new constructor head. -/
private theorem mapMethods {carrier : Nat} {D T E U : Family d}
    {src dst : Args (d+n)} {S g : Term (d+n)}
    (a : D.Ctor → E.Ctor) (z : T.Ctor → U.Ctor)
    (key : ∀ t, (z t).key = t.key)
    (marked : ∀ c r, mark b carrier D c = some r →
      ∃ r', mark b carrier E (a c) = some r' ∧
        ∀ u, (rowAction r (parameters D.arity src) S g u).levels f =
          rowAction r' (parameters E.arity (args f src)) (S.levels f) (g.levels f) (u.levels f))
    {cs : List D.Ctor} {ts : List T.Ctor} {u t : Term (d+n)}
    (ok : methodActions b carrier D T (parameters D.arity src) dst S g cs ts u = some t) :
    methodActions b carrier E U (parameters E.arity (args f src)) (args f dst)
      (S.levels f) (g.levels f) (cs.map a) (ts.map z) (u.levels f) = some (t.levels f) := by
  induction cs generalizing ts u with
  | nil =>
    cases ts with
    | nil => cases ok; rfl
    | cons => contradiction
  | cons c cs ih =>
    cases ts with
    | nil => contradiction
    | cons x xs =>
      rw [methodActions] at ok
      obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r',hr',eq⟩ := marked c r hr
      have step := ih rest
      rw [Term.levels, eq, applyArgs_map] at step
      simp only [List.map_cons, methodActions, hr', Option.bind_eq_bind, Option.bind_some, key]
      exact step

private theorem methodActions_map (zero : f 0 = 0) {carrier : Nat} {D T : Family d}
    {src dst : Args (d+n)} {S g u t : Term (d+n)}
    (ok : methodActions b carrier D T (parameters D.arity src) dst S g
      D.ctors T.ctors u = some t) :
    methodActions b carrier (family f D) (family f T)
      (parameters (family f D).arity (args f src)) (args f dst) (S.levels f) (g.levels f)
      (family f D).ctors (family f T).ctors (u.levels f) = some (t.levels f) := by
  obtain ⟨target,ctors,key⟩ : ∃ target : T.Ctor → (family f T).Ctor,
      (family f T).ctors = T.ctors.map target ∧ ∀ x, (target x).key = x.key := by
    obtain ⟨_,_,_,i,_,_,_,_,_⟩ := T
    cases i <;> exact ⟨ctor f,rfl,fun _ => rfl⟩
  rw [ctors]
  obtain ⟨a,k,ps,i,v,cs,elim,l,more⟩ := D
  cases i
  · let D := Family.mk a k ps none v cs elim l more
    refine mapMethods (D := D) (E := family f D) (ctor f) target key ?_ ok
    intro c r hr
    refine ⟨_,mark_none f zero hr,fun w => ?_⟩
    rw [rowAction_map, parameters_map zero]
    rfl
  · rename_i i
    let D := Family.mk a k ps (some i) v cs elim l more
    refine mapMethods (D := D) (E := family f D) (ctor f) target key ?_ ok
    intro c r hr
    refine ⟨_,mark_some f zero hr,fun w => ?_⟩
    rw [rowAction_map, parameters_map zero]
    rfl

private theorem layerAction_map {cat : Catalog d} (h : Stable f cat) (v : Nat)
    (L : Layer d k) (s : Subst (d+k) (d+n)) (S R g x t : Term (d+n))
    (ok : layerAction b cat v L s S R g x = some t) :
    layerAction b (cat.map (inst f)) (f v) (layer f L) (images f s)
      (S.levels f) (R.levels f) (g.levels f) (x.levels f) = some (t.levels f) := by
  unfold layerAction at ok
  obtain ⟨D,hd,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨T,ht,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨u,hu,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have methods := methodActions_map h.zero hu
  have dst : (layer f L).target = ident f L.target := rfl
  have slot : (layer f L).carrier = L.carrier := rfl
  simp only [layerAction, source, dst, slot, h.resolveAt hd, h.resolveAt ht,
    Option.bind_eq_bind, Option.bind_some, family_univ, h.modeAt (resolve_mem hd) hr,
    ← actuals_map f L]
  refine Option.bind_eq_some_iff.mpr ⟨u.levels f,?_,?_⟩
  · rw [family_key f T]
    obtain ⟨_,_,_,i,_,_,_,_,_⟩ := D
    cases i <;>
      simp only [family, Term.levels, Specialize.weaken, Specialize.subst, parameters_map h.zero,
        applyArgs_map, Key.term, Specialize.rule, Rule.key, Specialize.slot] at methods ⊢
    all_goals exact methods
  · simp only [layer, Term.levels]
    cases L.selector <;>
      simp only [Option.map_some, Option.map_none, Term.levels, Specialize.subst] <;>
      rfl

/-- Successful generation commutes with specialization when it fixes zero
and the catalog retains its resolved instances and selected linear modes. -/
theorem action_map {cat : Catalog d} (h : Stable f cat) (v : Nat)
    (res : Result d b k) (s : Subst (d+k) (d+n)) (S R g x t : Term (d+n))
    (ok : action cat v res s S R g x = some t) :
    action (cat.map (inst f)) (f v) (result f res) (images f s)
      (S.levels f) (R.levels f) (g.levels f) (x.levels f) = some (t.levels f) := by
  induction res generalizing n with
  | fixed => cases ok; rfl
  | direct i =>
    cases ok
    rw [result, action, Term.levels, Specialize.applyIndex]
  | layer L => exact layerAction_map h v L s S R g x t ok
  | request q a rest ih =>
    rw [action] at ok
    obtain ⟨body,hbody,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have step := ih _ _ _ _ _ _ hbody
    simp only [Specialize.lift, Term.levels, Specialize.weaken] at step
    rw [result, action, step, Term.levels, Specialize.subst]
    rfl

end Linea.Core.Mixed.Spec
