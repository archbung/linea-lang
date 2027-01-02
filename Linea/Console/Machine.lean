import Linea.Console.Progress

namespace Linea.Console
open Core Core.Checker Core.Dispatch
variable {d : Nat} {ds : Library d}

structure Program (ds : Library d) where
  port : Protocol ds
  state : Term d
  start : Term d
  advance : Term d
  small : Ty ds state (.univ 0)
  initial : Ok ds start state
  transition : Ok ds advance (arrow state (applied port.family state))

namespace Program
variable (m : Program ds)

/-- A closed state, with no unchecked store or outstanding host request. -/
abbrev Cursor := {s : Term d // Ok ds s m.state}

def first : m.Cursor := ⟨m.start,m.initial⟩

/-- Independent specification by compatible Core reduction and constructor introduction. -/
def Shows (s : Term d) (r : Stop d) :=
  ∃ u, Mixed.Steps ds.program (n := 0) (call m.advance s) (encoded m.port u r) ∧
    NF ds (encoded m.port u r)

def observe (s : m.Cursor) : Option (Stop d) :=
  decode m.port (evaluateTotal (applyOk m.transition s.property)).value

theorem progress (s : m.Cursor) :
    ∃ r, m.observe s = some r ∧ m.Shows s.val r ∧ Resumes m.port m.state r := by
  let e := evaluateTotal (applyOk m.transition s.property)
  obtain ⟨r,u,eq,h⟩ := coverage m.port m.small e.checked e.normal
  change e.value = _ at eq
  exact ⟨r,by change decode m.port e.value = _; rw [eq,decode_encoded],
    ⟨u,eq ▸ e.path,eq ▸ e.normal⟩,h⟩

theorem observed (s : m.Cursor) (r : Stop d) : m.observe s = some r ↔ m.Shows s.val r := by
  constructor
  · intro h
    obtain ⟨_,e,k,_⟩ := m.progress s
    cases e.symm.trans h
    exact k
  · rintro ⟨u,path,nf⟩
    unfold observe
    rw [← (evaluateTotal (applyOk m.transition s.property)).uniqueValue path nf,decode_encoded]

theorem responds (s : m.Cursor) {r : Stop d} (h : m.observe s = some r) :
    Resumes m.port m.state r := by
  obtain ⟨_,e,_,k⟩ := m.progress s
  cases e.symm.trans h
  exact k

/-- Check the actual application and retain its normal form, so a continuing
client does not accumulate a growing sequence of unapplied callbacks. -/
def next (t : Term d) : Option m.Cursor :=
  (runTotal ds .empty t m.state Budget.empty).map fun r => ⟨r.value,r.checked⟩

theorem next_total {t : Term d} (ok : Ok ds t m.state) :
    m.next t = some ⟨(evaluateTotal ok).value,(evaluateTotal ok).checked⟩ := by
  rw [next,runTotal_eq_some ok]; rfl

def Returns (t v : Term d) := Mixed.Steps ds.program (n := 0) t v ∧ NF ds v

theorem next_iff {t : Term d} (ok : Ok ds t m.state) (v : m.Cursor) :
    m.next t = some v ↔ Returns (ds := ds) t v.val := by
  rw [m.next_total ok,Option.some.injEq]
  constructor
  · rintro rfl
    exact ⟨(evaluateTotal ok).path,(evaluateTotal ok).normal⟩
  · rintro ⟨p,n⟩
    exact Subtype.ext ((evaluateTotal ok).uniqueValue p n).symm

end Program

inductive Event where
  | read (a : Answer)
  | write (byte : UInt8) (r : Ack)
  deriving Repr, DecidableEq

inductive Endpoint where
  | returned (o : Outcome)
  | reading
  | writing (b : UInt8)
  deriving Repr, DecidableEq

def endpoint : Stop d → Endpoint
  | .done o => .returned o
  | .read _ => .reading
  | .write b _ => .writing b

/-- Only matching replies may reach a continuation. -/
inductive Supplies (p : Protocol ds) : Stop d → Event → Term d → Prop where
  | read : Supplies p (.read k) (.read a) (call k (p.answer.put a))
  | write : Supplies p (.write b k) (.write b r) (call k (p.ack.put r))

def supplyReply (p : Protocol ds) : Stop d → Event → Option (Term d)
  | .read k, .read a => some (call k (p.answer.put a))
  | .write b k, .write c r => if b = c then some (call k (p.ack.put r)) else none
  | _, _ => none

theorem supplies_iff (p : Protocol ds) {r : Stop d} {e : Event} {t : Term d} :
    supplyReply p r e = some t ↔ Supplies p r e t := by
  constructor
  · cases r <;> cases e <;> simp [supplyReply]
    · rintro rfl; exact .read
    · rintro rfl rfl; exact .write
  · intro h
    cases h <;> simp [supplyReply]

namespace Program
variable (m : Program ds)

theorem legal (s : m.Cursor) {r : Stop d} {e : Event} {t : Term d}
    (h : m.observe s = some r) (a : Supplies m.port r e t) : Ok ds t m.state := by
  have z := m.responds s h
  cases a with
  | read => exact z (m.port.answer.checked _)
  | write => exact z (m.port.ack.checked _)

/-- A declined wait consumes the very same callback. Retain the proof
that this specific successor is checked at the machine state type. -/
def decline (s : m.Cursor) (r : Stop d) (h : m.observe s = some r) :
    Option {t : Term d // Ok ds t m.state} :=
  match r with
  | .done _ => none
  | .read f => m.port.answer.cancel.map fun a => ⟨call f a.val,m.responds s h a.property⟩
  | .write _ f => m.port.ack.cancel.map fun a => ⟨call f a.val,m.responds s h a.property⟩

/-- A reference history mentions only reductions, constructor forms and
the association of each reply with the corresponding request. -/
inductive History : Term d → List Event → Endpoint → Prop where
  | stop : m.Shows s r → History s [] (endpoint r)
  | more : m.Shows s r → Supplies m.port r e t → Returns (ds := ds) t v →
      History v es out → History s (e::es) out

def script (s : m.Cursor) : List Event → Option Endpoint
  | [] => (m.observe s).map endpoint
  | e :: es => do
    let r ← m.observe s
    let t ← supplyReply m.port r e
    let v ← m.next t
    script v es

theorem script_iff (s : m.Cursor) (es : List Event) (out : Endpoint) :
    m.script s es = some out ↔ m.History s.val es out := by
  induction es generalizing s with
  | nil =>
    rw [script,Option.map_eq_some_iff]
    constructor
    · rintro ⟨r,h,rfl⟩
      exact .stop ((m.observed s r).mp h)
    · intro h
      cases h with
      | stop p => exact ⟨_,(m.observed s _).mpr p,rfl⟩
  | cons e es ih =>
    simp only [script,bind,Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r,h,t,a,v,n,g⟩
      have k := (supplies_iff _).mp a
      exact .more ((m.observed s r).mp h) k
        ((m.next_iff (m.legal s h k) v).mp n) ((ih v).mp g)
    · intro h
      cases h with
      | more p a n g =>
        have obs := (m.observed s _).mpr p
        have ok := m.legal s obs a
        let v : m.Cursor :=
          ⟨_,ok.admitted,Mixed.Checked.preserve (Library.loaded ok.admitted) ok.checks n.1⟩
        exact ⟨_,obs,_,(supplies_iff _).mpr a,v,(m.next_iff ok v).mpr n,(ih v).mpr g⟩

end Program
end Linea.Console
