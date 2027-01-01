import Linea.Core.Mixed.TotalEvaluation

/-! A script is a sequence of live, checked clients of the current state.
The protocol chooses labels and legal replies on the typed source normal
form. It may use the type when two legal states have the same erasure.
See `Cursor.play_append` and `Bisimulation.agree`. -/
namespace Linea.Core.Mixed.Runtime.Script
open Linea.Core.Mixed.Checker
variable {d : Nat} {ds : Library d} {E V : Type}

/-- The whole state, including unforced fields and pending callbacks. -/
structure Cursor (ds : Library d) where
  term : Term d
  type : Term d
  checked : Judgment ds .empty term type Budget.empty

/-- A reply encodes a live use of the state. The function can be an
observation, or a client of its output, including a reply to a callback.
The new type may depend on the supplied event and the old index. -/
structure Frame (ds : Library d) (a : Term d) where
  fn : Term d
  result : Term d
  grade : Grade
  live : grade ≠ .zero
  checked : Judgment ds .empty fn (.pi grade a result.weaken) Budget.empty

/-- Both operations receive the type and then the normal form.
The client specifies what to reveal and how to encode a legal event.
An unsupported event returns none. -/
structure Protocol (ds : Library d) (E V : Type) where
  view : Term d → Term d → V
  reply : (a : Term d) → Term d → E → Option (Frame ds a)

namespace Cursor

def normal (x : Cursor ds) : Cursor ds :=
  ⟨(evaluateTotal x.checked).value, x.type, (evaluateTotal x.checked).checked⟩

theorem path (x : Cursor ds) : Steps (program ds) (n := 0) x.term x.normal.term :=
  (evaluateTotal x.checked).path

theorem normal_eq {x y : Cursor ds} (ty : x.type = y.type)
    (steps : Steps (program ds) (n := 0) x.term y.term) : x.normal = y.normal := by
  have e := (evaluateTotal x.checked).uniqueValue
    (steps.trans y.path) (evaluateTotal y.checked).normal
  unfold normal
  congr 1
  exact e.symm

theorem normal_idem (x : Cursor ds) : x.normal.normal = x.normal :=
  (normal_eq (x := x) (y := x.normal) rfl x.path).symm

/-- Apply the selected frame to the actual state, preserving payment. -/
def plug (x : Cursor ds) (f : Frame ds x.type) : Cursor ds :=
  ⟨.app f.grade f.fn x.term, f.result, by
    have ready := Ready.ofValid (ds := ds) (l := .empty) trivial (loaded x.checked.admitted)
    have ty := ready.apply f.checked.checks.typed x.checked.checks.typed (.refl _)
    rw [Term.instantiate_weaken] at ty
    have paid := f.checked.checks.usage.app (q := f.grade) (fun _ => x.checked.checks.usage)
    have eq : Budget.add (Budget.empty : Budget 0) (Budget.scale f.grade Budget.empty)
        = Budget.empty := funext fun i => Fin.elim0 i
    rw [eq] at paid
    exact ⟨x.checked.admitted,trivial,ty,paid⟩⟩

theorem plug_normal (x : Cursor ds) (f : Frame ds x.type) :
    (x.plug f).normal = (x.normal.plug f).normal :=
  normal_eq rfl (x.path.map (Term.app f.grade f.fn) Step.appR)

def offer (p : Protocol ds E V) (x : Cursor ds) (e : E) :=
  p.reply x.type x.normal.term e

def label (p : Protocol ds E V) (x : Cursor ds) := p.view x.type x.normal.term

def advance (p : Protocol ds E V) (x : Cursor ds) (e : E) : Option (Cursor ds) :=
  (x.offer p e).map x.plug

def next (p : Protocol ds E V) (x : Cursor ds) (e : E) : Option (Cursor ds) :=
  (x.advance p e).map normal

theorem next_normal (p : Protocol ds E V) (x : Cursor ds) (e : E) :
    x.normal.next p e = x.next p e := by
  unfold next advance offer
  rw [normal_idem]
  change ((p.reply x.type x.normal.term e).map x.normal.plug).map normal = _
  cases p.reply x.type x.normal.term e with
  | none => rfl
  | some f => exact congrArg some (x.plug_normal f).symm

/-- Reference execution records one label per accepted event.
An empty script returns the current normal form without another event. -/
def play (p : Protocol ds E V) (x : Cursor ds) : List E → Option (List V × Cursor ds)
  | [] => some ([],x.normal)
  | e :: es => do
    let y ← x.next p e
    let (vs,z) ← play p y es
    return (y.label p :: vs,z)

theorem play_normal (p : Protocol ds E V) (x : Cursor ds) (es : List E) :
    x.normal.play p es = x.play p es := by
  cases es with
  | nil => rw [play,play,normal_idem]
  | cons => rw [play,play,next_normal]

theorem play_append (p : Protocol ds E V) (x : Cursor ds) (es fs : List E) :
    x.play p (es ++ fs) = do
      let (vs,y) ← x.play p es
      let (ws,z) ← y.play p fs
      return (vs ++ ws,z) := by
  induction es generalizing x with
  | nil =>
    simp only [List.nil_append,play,bind,Option.bind_some,play_normal]
    cases x.play p fs <;> rfl
  | cons e es ih =>
    rw [List.cons_append,play,play]
    cases x.next p e with
    | none => rfl
    | some y =>
      simp only [bind,Option.bind_some,ih]
      cases y.play p es with
      | none => rfl
      | some pair =>
        simp only [Option.bind_some,pure]
        cases pair.2.play p fs <;> rfl

end Cursor

variable {p : Protocol ds E V} {q : Protocol ds E V} {R : Cursor ds → Cursor ds → Prop}

/-- The relation preserves labels, matches rejections and relates
successors after each common legal event. No equality of producers
or their hidden states is required. -/
structure Bisimulation (p q : Protocol ds E V) (R : Cursor ds → Cursor ds → Prop) : Prop where
  labels : ∀ {x y}, R x y → x.label p = y.label q
  step : ∀ {x y}, R x y → ∀ e,
    (x.next p e = none ∧ y.next q e = none) ∨
    ∃ a b, x.next p e = some a ∧ y.next q e = some b ∧ R a b

theorem Bisimulation.agree (h : Bisimulation p q R) {x y : Cursor ds}
    (related : R x.normal y.normal) (es : List E) :
    (x.play p es = none ∧ y.play q es = none) ∨
    ∃ vs a b, x.play p es = some (vs,a) ∧ y.play q es = some (vs,b) ∧ R a b := by
  induction es generalizing x y with
  | nil => exact .inr ⟨[],_,_,rfl,rfl,related⟩
  | cons e es ih =>
    have step := h.step related e
    rw [Cursor.next_normal,Cursor.next_normal] at step
    rw [Cursor.play,Cursor.play]
    rcases step with ⟨l,r⟩ | ⟨a,b,l,r,rel⟩
    · rw [l,r]; exact .inl ⟨rfl,rfl⟩
    · rw [l,r]
      have fixed {u v : Cursor ds} {m : Protocol ds E V} (k : u.next m e = some v) :
          v.normal = v := by
        obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp k
        exact z.normal_idem
      have related' : R a.normal b.normal := by rwa [fixed l,fixed r]
      simp only [bind,Option.bind_some]
      rcases ih related' with ⟨i,j⟩ | ⟨vs,c,d,i,j,tail⟩
      · rw [i,j]; exact .inl ⟨rfl,rfl⟩
      · rw [i,j,h.labels rel]
        exact .inr ⟨_,c,d,rfl,rfl,tail⟩

end Linea.Core.Mixed.Runtime.Script
