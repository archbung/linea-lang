import Linea.Core.Typing
import Linea.Core.Demand

/-! Recognize shared method groups by declaration level along the
application spine. This is a syntactic judgment, before reduction. -/
namespace Linea.Core

namespace Usage

/-- A shared group has two methods plus `extra`. While pending, skip
the erased prefix. Once collecting, `extra` counts the methods still
needed before the final one. Even collecting 0 still needs that last arm.
Letting an unfinished group escape could lose the sharing constraint. -/
inductive State (k : Nat) where
  | run (cost : Cost k)
  | pending (erased extra : Nat)
  | collecting (extra : Nat) (arms : Cost k)
  | failed

variable {k d n : Nat}

/-- Only a completed spine may leave the scanner in a live position. -/
def State.out : State k → Cost k
  | .run cost => cost
  | _ => .invalid

/-- A group closes with its last method. The tag and any further
arguments are ordinary sequential applications. -/
def State.advance (s : State k) (q : Grade) (arg : Cost k) : State k :=
  match s with
  | .run f => .run (.seq f (.pay q (if q = .zero then .atom else arg)))
  | .pending (r+1) m => if q = .zero then .pending r m else .failed
  | .pending 0 m => if q = .one then .collecting m arg else .failed
  | .collecting (m+1) arms => if q = .one then .collecting m (.alt arms arg) else .failed
  | .collecting 0 arms => if q = .one then .run (.alt arms arg) else .failed
  | .failed => .failed

def start (S : Signature d) (c : Fin d) : State (d+n) :=
  match S.choice c with
  | some g => .pending g.erased g.extra
  | none => .run (.var (Slot.decl c))

def scan (S : Signature d) : {n : Nat} → Term (d+n) → State (d+n)
  | _, .var i => Slot.split (fun j => .run (.var (Slot.loc j))) (start S) i
  | _, .univ _ | _, .pi .. => .run .atom
  | n, .lam q _ t => .run (.bind q (scan S (n := n+1) t).out)
  | _, .app q f x => (scan S f).advance q (scan S x).out

/-- Local grades are supplied by the caller. Declaration slots are unrestricted. -/
def allowance (u : Budget n) : Budget (d+n) := Slot.split u (fun _ => .many)

def Demand (S : Signature d) (t : Term (d+n)) (u : Budget n) : Prop :=
  Use (scan S t).out (allowance u)

def check (S : Signature d) (t : Term (d+n)) (u : Budget n) : Bool :=
  (scan S t).out.check (allowance u)

theorem check_iff (S : Signature d) (t : Term (d+n)) (u : Budget n) :
    check S t u = true ↔ Demand S t u := Cost.check_iff

end Usage

/-- The static and quantitative judgments share a signature and a term.
Only the quantitative conjunct is decided by Usage.check. -/
def Checks {d n} (S : Signature d) (C : Conversion d) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) : Prop :=
  l.Valid S C ∧ HasType d C (l.context S) t a ∧ Usage.Demand S t u

namespace Checks
variable {d n : Nat} {S : Signature d} {C : Conversion d} {l : Locals d n}
  {t a : Term (d+n)} {u : Budget n}

theorem valid (h : Checks S C l t a u) : l.Valid S C := h.1
theorem typed (h : Checks S C l t a u) : HasType d C (l.context S) t a := h.2.1
theorem usage (h : Checks S C l t a u) : Usage.Demand S t u := h.2.2

theorem build (valid : l.Valid S C) (typed : HasType d C (l.context S) t a)
    (usage : Usage.Demand S t u) : Checks S C l t a u :=
  ⟨valid, typed, usage⟩

end Checks

theorem checks_iff {d n} (S : Signature d) (C : Conversion d) (l : Locals d n)
    (t a : Term (d+n)) (u : Budget n) :
    Checks S C l t a u ↔
    l.Valid S C ∧ HasType d C (l.context S) t a ∧ Usage.check S t u = true := by
  rw [Usage.check_iff]
  rfl

end Linea.Core
