import CoreTests.RowTable
import CoreTests.RowDispatch
import Linea.Core.Decision

/-! Connect the existing total decisions to the reference admission,
signature and dispatch equations. Keep the compatible closure and
typing rules fixed, including beta at matching grades only. -/
namespace RowDecision
open Linea.Core Linea.Core.Checker
variable {d n : Nat} (ds : Library d)

inductive Reduce (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | root : RowDispatch.step ds t = some u → Reduce ds t u
  | beta : Reduce ds (.app q (.lam q a b) x) (b.instantiate x)
  | piL : Reduce ds a c → Reduce ds (.pi q a b) (.pi q c b)
  | piR {n : Nat} {b e : Term (d+(n+1))} {q} {a : Term (d+n)} :
      Reduce ds b e → Reduce ds (.pi q a b) (.pi q a e)
  | lamL : Reduce ds a c → Reduce ds (.lam q a b) (.lam q c b)
  | lamR {n : Nat} {b e : Term (d+(n+1))} {q} {a : Term (d+n)} :
      Reduce ds b e → Reduce ds (.lam q a b) (.lam q a e)
  | appL : Reduce ds a c → Reduce ds (.app q a b) (.app q c b)
  | appR : Reduce ds b e → Reduce ds (.app q a b) (.app q a e)

theorem reduce_iff (t u : Term (d+n)) : Reduce ds t u ↔ Step ds t u := by
  constructor
  · intro h
    induction h with
    | root h => exact .root (by rwa [← RowDispatch.step_eq])
    | beta => exact .beta
    | piL _ ih => exact .piL ih
    | piR _ ih => exact .piR ih
    | lamL _ ih => exact .lamL ih
    | lamR _ ih => exact .lamR ih
    | appL _ ih => exact .appL ih
    | appR _ ih => exact .appR ih
  · intro h
    induction h with
    | root h => exact .root (by rwa [RowDispatch.step_eq])
    | beta => exact .beta
    | piL _ ih => exact .piL ih
    | piR _ ih => exact .piR ih
    | lamL _ ih => exact .lamL ih
    | lamR _ ih => exact .lamR ih
    | appL _ ih => exact .appL ih
    | appR _ ih => exact .appR ih

inductive Convert (ds : Library d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | red : Reduce ds a b → Convert ds a b
  | refl (a) : Convert ds a a
  | symm : Convert ds a b → Convert ds b a
  | trans : Convert ds a b → Convert ds b c → Convert ds a c

theorem convert_eq : @Convert d ds = @Conv d ds := by
  funext n x y
  apply propext
  constructor
  · intro h
    induction h with
    | red h => exact .red ((reduce_iff ds _ _).mp h)
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ h k => exact .trans h k
  · intro h
    induction h with
    | red h => exact .red ((reduce_iff ds _ _).mpr h)
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ h k => exact .trans h k

variable (l : Locals d n) (x y a : Term (d+n)) (u : Budget n)

theorem checking :
    verdict (some (Checker.check ds l x a u)) = .accepted ↔
      RowTable.admit ds = true ∧ Checks (RowTable.signature ds) (Convert ds) l x a u := by
  rw [check_accepted, RowTable.admit_eq, RowTable.signature_eq, convert_eq]
  rfl

theorem equality :
    verdict (some (Checker.equal ds l x y a)) = .accepted ↔
      RowTable.admit ds = true ∧ l.Valid (RowTable.signature ds) (Convert ds) ∧
      HasType d (Convert ds) (l.context (RowTable.signature ds)) x a ∧
      HasType d (Convert ds) (l.context (RowTable.signature ds)) y a ∧ Convert ds x y := by
  rw [equal_accepted, RowTable.admit_eq, RowTable.signature_eq, convert_eq]
  rfl

end RowDecision
