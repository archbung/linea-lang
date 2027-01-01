import Linea.Core.Mixed.LayerTypedSpine
import Linea.Core.Mixed.RowTyped

/-! Follow the constructor lists in lockstep. The tests on the original
field spines recover the actual target constructor type at each step. -/
namespace Linea.Core.Mixed.Layer
open Dispatch
variable {d k n v u : Nat} {b : Bool} {ds : Library d} {Γ : Context (d+n)}
  {D T : Family d} {L : Layer d k} {s : Subst (d+k) (d+n)} {S R J g f y p : Term (d+n)}

private theorem paired_cons {a : Nat} (m : Match a D T)
    {c : D.Ctor} {t : T.Ctor} {cs : List D.Ctor} {ts : List T.Ctor}
    (rows : HEq (shapes D (c :: cs)) (shapes T (t :: ts))) :
    HEq (c.fields.ctor (.univ 0)) (t.fields.ctor (.univ 0)) ∧ HEq (shapes D cs) (shapes T ts) := by
  have e := m.arity
  cases D
  cases T
  simp only at e
  subst_vars
  have h := List.cons.inj (eq_of_heq rows)
  exact ⟨heq_of_eq h.1, heq_of_eq h.2⟩

private theorem paired_type (m : Match L.carrier D T)
    {c : D.Ctor} {t : T.Ctor} {row : ResponseRow d D.index.isSome b D.arity}
    (ok : mark b L.carrier D c = some row) (ok' : (mark b L.carrier T t).isSome = true)
    (shape : HEq (c.fields.ctor (.univ 0)) (t.fields.ctor (.univ 0)))
    (len : L.args.length + 1 = T.arity) (s : Subst (d+k) (d+n)) (R : Term (d+n)) :
    ∃ H : Term (d+D.arity),
      (T.constructorBody t).subst (parameters T.arity (L.actuals s R)) =
        (c.fields.ctor H).subst (parameters D.arity (L.actuals s R)) ∧
      H.subst (parameters D.arity (L.actuals s R)) = applyArgs T.key.term (L.actuals s R) := by
  have e := m.arity
  have i := m.index
  have head := head_actual T T.key len s R
  cases D
  obtain ⟨_, l, _, j, _, _, _, _, _⟩ := T
  simp only at e
  subst l
  simp only at i
  have eq := eq_of_heq i
  subst j
  obtain ⟨_, _, hc⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, ht⟩ := Option.isSome_iff_exists.mp ok'
  obtain ⟨_, _, ht⟩ := Option.bind_eq_some_iff.mp ht
  have fields := marked_inj hc ht (eq_of_heq shape)
  refine ⟨_, ?_, head⟩
  rw [fields]
  rfl

theorem linear_grade {a : Nat} (h : aligned b a D T v u = true) :
    D.methodGrade = .one := by
  have nr : D.recursive = false := by
    rw [Family.recursive, List.any_eq_false]
    intro c hc
    obtain ⟨_, he⟩ := Option.isSome_iff_exists.mp ((aligned_marks h).1 c hc)
    obtain ⟨_, _, hm⟩ := Option.bind_eq_some_iff.mp he
    simp only [marked_nonrecursive hm, Bool.false_eq_true, not_false_eq_true]
  rw [Family.methodGrade, nr]
  rfl

theorem methodActions_typed (w : Ready ds Γ) (alignedRows : aligned b L.carrier D T v u = true)
    (mode : Key d × ElimMode) (hq : mode.2.grade = .one)
    (mem : ∀ x ∈ T.entries, x ∈ entries ds) (len : L.args.length + 1 = T.arity)
    (hR : Has ds Γ (L.apply T s R)) (hS : Typed ds Γ S (seedTy b J v))
    (hg : Typed ds Γ g (callbackTy b J S R))
    (beta : ∀ {m k'} (ρ : Ren (d+n) (d+m)) (i : Index d D.index.isSome k')
      (z : Subst (d+k') (d+m)) (y : Term (d+m)),
      Conv (program ds) (i.applyTo ((applyArgs T.key.term (L.actuals s R)).rename ρ) z)
        (.app .zero (i.applyTo (p.rename ρ) z) y))
    {cs : List D.Ctor} {ts : List T.Ctor}
    (sub : ∀ t ∈ ts, t ∈ T.ctors) (rows : HEq (shapes D cs) (shapes T ts))
    (hf : Typed ds Γ f ((Rule.mk D mode).scheme.methods (parameters D.arity (L.actuals s S)) p cs))
    (ha : methodActions b L.carrier D T (parameters D.arity (L.actuals s S))
      (L.actuals s R) S g cs ts f = some y) :
    Typed ds Γ y ((Rule.mk D mode).scheme.result (parameters D.arity (L.actuals s S)) p) := by
  have m := matching alignedRows
  have pair := actual_pair (len.trans m.arity) m.bound s S R
  induction cs generalizing f ts with
  | nil =>
    cases ts <;> cases ha
    exact hf
  | cons c cs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [methodActions] at ha
      obtain ⟨row,ok,ha⟩ := Option.bind_eq_some_iff.mp ha
      have tt := sub t List.mem_cons_self
      have ht : (t.key,T.constructorType t) ∈ entries ds := by
        apply mem
        rw [Family.entries]
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,tt,rfl⟩))
      obtain ⟨shape,tail⟩ := paired_cons m rows
      obtain ⟨H,eq,head⟩ := paired_type m ok ((aligned_marks alignedRows).2 t tt) shape len s R
      have ctor := supply w (D := T) (mem _ (by simp [Family.entries])) len hR (B := T.constructorBody t) ht
      rw [eq] at ctor
      obtain ⟨_,_,hm⟩ := Option.bind_eq_some_iff.mp ok
      have grade : (Rule.mk D mode).scheme.methodGrade = .one :=
        linear_grade (D := D) alignedRows
      rw [Family.methods, grade] at hf
      obtain ⟨_, sort⟩ := hf.regular w.valid
      obtain ⟨_,_,dom,_⟩ := sort.pi_inv
      have branch := rowAction_typed w hq hm pair.1 pair.2 hS hg ctor dom (by rw [head]; exact beta)
      have app := w.apply hf branch (.refl _)
      rw [Term.instantiate_weaken] at app
      exact ih (fun t h => sub t (List.mem_cons_of_mem _ h)) tail app ha

end Linea.Core.Mixed.Layer
