import Linea.Core.Mixed.LayerTypedAlign
import Linea.Core.Mixed.Static
import Linea.Core.Mixed.RowTypedBase

/-! A well-typed layer gives all arguments for any other declaration
with the same parameter telescope. In particular, this supplies the
eliminator of the offer and every constructor of the response. -/
namespace Linea.Core.Mixed.Layer
open Dispatch
variable {d n k a : Nat} {ds : Library d} {Γ : Context (d+n)} {L : Layer d k}
  {s : Subst (d+k) (d+n)} {S : Term (d+n)} {D T : Family d}

/-- Reuse the parameter images of a typed spine at another declaration
whose parameter telescope is identical. -/
theorem transfer (w : Ready ds Γ) (p : Parameters d a)
    {key key' : Key d} {A B : Term (d+a)} {r : Subst (d+a) (d+n)}
    (fixed : Fixed r) (mem : (key,p.bind A) ∈ entries ds) (other : (key',p.bind B) ∈ entries ds)
    (h : Has ds Γ (many .zero key.term (p.values r))) :
    Typed ds Γ (many .zero key'.term (p.values r)) (B.subst r) := by
  induction p with
  | nil =>
    rw [Parameters.bind] at other
    rw [← w.lookup other fixed]
    exact .var
  | @snoc k p a ih =>
    simp only [Parameters.values,many,uniform,List.map_append,Dispatch.append] at h ⊢
    let t : Subst (d+k) (d+n) := fun i => r i.succ
    have q : Fixed t := by
      intro j
      unfold t
      rw [← Slot.decl_succ]
      exact fixed j
    have e := Parameters.principal w p (A := .pi .zero a A) q mem (Has.fn h)
    have f := ih (A := .pi .zero a A) (B := .pi .zero a B) q mem other (Has.fn h)
    rw [Term.subst] at e f
    have app := w.apply f (e.advance w h).1 (.refl _)
    have back : Slot.cons (r 0) t = r := by funext i; cases i using Fin.cases <;> rfl
    rwa [Term.open_sub, back] at app

theorem resolved_entries {id : InstanceId} (h : resolve (catalog ds) id = some D) :
    ∀ x ∈ D.entries, x ∈ entries ds := by
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨b,hb,he⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hi)
  cases b <;> cases he
  exact fun x hx => List.mem_flatMap.mpr ⟨_, hb, hx⟩

theorem supply (w : Ready ds Γ) (mem : (D.key, D.familyType) ∈ entries ds)
    (len : L.args.length + 1 = D.arity) (h : Has ds Γ (L.apply D s S))
    {key : Key d} {B : Term (d+D.arity)} (other : (key,D.params.bind B) ∈ entries ds) :
    Typed ds Γ (applyArgs key.term (L.actuals s S)) (B.subst (parameters D.arity (L.actuals s S))) := by
  have head : Has ds Γ (applyArgs D.key.term (L.actuals s S)) := by
    unfold Layer.apply at h
    split at h
    · exact h
    · exact Has.fn h
  have fixed : Fixed (parameters D.arity (L.actuals s S)) := Subst.preserves_ofLocals _ _
  rw [← actual_values D.params len] at head
  have ty := transfer w D.params fixed mem other head
  rwa [many, actual_values _ len] at ty

theorem index_agrees (m : Match L.carrier D T) (len : L.args.length + 1 = D.arity)
    (s : Subst (d+k) (d+n)) (S R : Term (d+n)) :
    T.index.map (Term.subst (parameters T.arity (L.actuals s R))) =
      D.index.map (Term.subst (parameters D.arity (L.actuals s S))) := by
  have agree := (actual_pair len m.bound s S R).1
  obtain ⟨ha,hi,_,fixed,_⟩ := m
  obtain ⟨_, _, _, idx, _, _, _, _, _⟩ := D
  obtain ⟨_, l, _, jdx, _, _, _, _, _⟩ := T
  simp only at ha
  subst l
  simp only at hi fixed ⊢
  rw [eq_of_heq hi]
  cases idx with
  | none => rfl
  | some _ => exact congrArg some (scoped_subst fixed agree).symm

end Linea.Core.Mixed.Layer
