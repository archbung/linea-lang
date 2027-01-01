import Linea.Core.Mixed.Replay
import Linea.Core.Mixed.Static
import Linea.Core.Certificate

/-! Replay the existing certificate syntax against one mixed table.
A cast checks destination formation even when both paths are empty.
`verify_iff` includes admission, validity of all locals and usage. -/
namespace Linea.Core.Mixed.Certificate
export Linea.Core.Certificate (Plan Outline)

variable {d n : Nat} {ds : Library d} {Γ : Context (d+n)} {t a : Term (d+n)}

/-- Applications and lambdas omit formation evidence recovered by
regularity in the soundness proof. -/
def synth (ds : Library d) {n} (Γ : Context (d+n)) (t : Term (d+n))
    (p : Plan d n) : Option (Term (d+n)) :=
  match p, t with
  | .atom, .var i => some (Γ i)
  | .atom, .univ i => some (.univ (i+1))
  | .pi i j, .pi _ a b => do
    let .univ u ← synth ds Γ a i | none
    let .univ v ← synth ds (n := n+1) (Context.push Γ a) b j | none
    return .univ (max u v)
  | .lam i j, .lam q a b => do
    let .univ _ ← synth ds Γ a i | none
    let B ← synth ds (n := n+1) (Context.push Γ a) b j
    return .pi q a B
  | .app i j, .app q f x => do
    let .pi r A B ← synth ds Γ f i | none
    let T ← synth ds Γ x j
    if q = r ∧ T = A then some (B.instantiate x) else none
  | .cast b w i j, _ => do
    let A ← synth ds Γ t i
    let .univ _ ← synth ds Γ b j | none
    if Replay.compare (program ds) A b w then some b else none
  | _, _ => none
termination_by structural p

theorem complete (ok : load ds = true) (h : Typed ds Γ t a) :
    ∃ p, synth ds Γ t p = some a := by
  induction h with
  | var | univ => exact ⟨.atom,rfl⟩
  | @conv _ _ _ _ b _ _ _ e i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    obtain ⟨w,hw⟩ := Replay.complete (disjoint ok) e
    exact ⟨.cast b w p q,by simp [synth,hp,hq,hw]⟩
  | pi _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.pi p q,by simp [synth,hp,hq]⟩
  | lam _ _ _ i _ j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.lam p q,by simp [synth,hp,hq]⟩
  | app _ _ _ _ _ _ i j =>
    obtain ⟨p,hp⟩ := i
    obtain ⟨q,hq⟩ := j
    exact ⟨.app p q,by simp [synth,hp,hq]⟩

theorem sound (g : Ready ds Γ) {p} (h : synth ds Γ t p = some a) :
    Typed ds Γ t a := by
  induction p with
  | atom =>
    cases t <;> rw [synth] at h <;> cases h
    · exact .var
    · exact .univ
  | pi _ _ i j =>
    cases t <;> rw [synth] at h <;> try contradiction
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    cases u <;> try contradiction
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases v <;> try contradiction
    cases h
    exact .pi (i g hu) (j (g.push (i g hu)) hv)
  | lam _ _ i j =>
    cases t <;> rw [synth] at h <;> try contradiction
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    cases u <;> try contradiction
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have v := g.push (i g hu)
    have body := j v hb
    obtain ⟨_,cod⟩ := body.regular v.valid
    exact .lam (i g hu) cod body
  | app _ _ i j =>
    cases t <;> rw [synth] at h <;> try contradiction
    obtain ⟨f,hf,h⟩ := Option.bind_eq_some_iff.mp h
    cases f <;> try contradiction
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i eq
    cases h
    obtain ⟨rfl,rfl⟩ := eq
    exact g.apply (i g hf) (j g hx) (.refl _)
  | cast _ _ _ _ i j =>
    rw [synth] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    cases u <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    rename_i eq
    cases h
    exact .conv (i g hA) (j g hu) (Replay.sound eq)

def context (ds : Library d) : {n : Nat} → Locals d n → Outline d n → Bool
  | _, .empty, .empty => true
  | _, .push l a, .push r p =>
    context ds l r && match synth ds (l.context (signature ds)) a p with
      | some (.univ _) => true
      | _ => false

theorem context_iff (ok : load ds = true) (l : Locals d n) :
    (∃ r, context ds l r = true) ↔ l.Valid (signature ds) (Conv (program ds)) := by
  induction l with
  | empty => exact ⟨fun _ => trivial,fun _ => ⟨.empty,rfl⟩⟩
  | push l a ih =>
    constructor
    · rintro ⟨o,h⟩
      cases o
      rw [context] at h
      obtain ⟨hr,hp⟩ := Bool.and_eq_true_iff.mp h
      split at hp <;> try contradiction
      rename_i e
      have v := ih.mp ⟨_,hr⟩
      exact ⟨v,_,sound (Ready.ofValid v ok) e⟩
    · rintro ⟨v,_,h⟩
      obtain ⟨r,hr⟩ := ih.mpr v
      obtain ⟨p,hp⟩ := complete ok h
      exact ⟨.push r p,by simp [context,hr,hp]⟩

/-- Use a single table for lookup, reduction and sharing. -/
def verify (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n)
    (r : Outline d n) (p : Plan d n) : Bool :=
  admit ds && context ds l r &&
    decide (synth ds (l.context (signature ds)) t p = some a) && Usage.check (signature ds) t u

/-- Failure of a particular outline or plan only invalidates that witness.
Existence of a successful pair characterizes the entire judgment. -/
theorem verify_iff (ds : Library d) (l : Locals d n) (t a : Term (d+n)) (u : Budget n) :
    (∃ r p, verify ds l t a u r p = true) ↔
      admit ds = true ∧ Checks (signature ds) (Conv (program ds)) l t a u := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,checks_iff]
  constructor
  · rintro ⟨r,p,⟨⟨ok,hr⟩,hp⟩,paid⟩
    have loaded := Mixed.loaded ok
    have v := (context_iff loaded l).mp ⟨r,hr⟩
    exact ⟨ok,v,sound (Ready.ofValid v loaded) hp,paid⟩
  · rintro ⟨ok,v,h,paid⟩
    have loaded := Mixed.loaded ok
    obtain ⟨r,hr⟩ := (context_iff loaded l).mpr v
    obtain ⟨p,hp⟩ := complete loaded h
    exact ⟨r,p,⟨⟨ok,hr⟩,hp⟩,paid⟩

end Linea.Core.Mixed.Certificate
