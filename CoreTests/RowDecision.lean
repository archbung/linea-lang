import CoreTests.RowTable
import CoreTests.RowDispatch
import Linea.Core.Public

/-! Connect the existing total decisions to the reference admission,
signature and dispatch equations. Keep the compatible closure and
typing rules fixed, including beta at matching grades only. -/
namespace RowDecision
open Linea.Core Linea.Core.Mixed.Checker
variable {d n : Nat} (xs : Mixed.Catalog d)

/-- The same comparison covers arbitrary origins and even failed loads. -/
theorem erase_root (x : Term (d+n)) :
    Mixed.Runtime.root (xs.map Mixed.Block.data) x =
      RowDispatch.root (xs.map Mixed.Instance.family) x := by
  rw [Mixed.Runtime.root_data, RowDispatch.root_eq]

inductive Reduce (ds : Families d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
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

theorem reduce_iff (t u : Term (d+n)) :
    Reduce (xs.map Mixed.Instance.family) t u ↔
    Mixed.Step (Mixed.program (xs.map Mixed.Block.data)) t u := by
  constructor
  · intro h
    induction h with
    | root h => exact .root (by rwa [Mixed.data_step, ← RowDispatch.step_eq])
    | beta => exact .beta
    | piL _ ih => exact .piL ih
    | piR _ ih => exact .piR ih
    | lamL _ ih => exact .lamL ih
    | lamR _ ih => exact .lamR ih
    | appL _ ih => exact .appL ih
    | appR _ ih => exact .appR ih
  · intro h
    induction h with
    | root h => exact .root (by rwa [RowDispatch.step_eq, ← Mixed.data_step])
    | beta => exact .beta
    | piL _ ih => exact .piL ih
    | piR _ ih => exact .piR ih
    | lamL _ ih => exact .lamL ih
    | lamR _ ih => exact .lamR ih
    | appL _ ih => exact .appL ih
    | appR _ ih => exact .appR ih

inductive Convert (ds : Families d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | red : Reduce ds a b → Convert ds a b
  | refl (a) : Convert ds a a
  | symm : Convert ds a b → Convert ds b a
  | trans : Convert ds a b → Convert ds b c → Convert ds a c

theorem convert_eq :
    @Convert d (xs.map Mixed.Instance.family) =
      @Mixed.Conv d (Mixed.program (xs.map Mixed.Block.data)) := by
  funext n x y
  apply propext
  constructor
  · intro h
    induction h with
    | red h => exact .red ((reduce_iff xs _ _).mp h)
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ h k => exact .trans h k
  · intro h
    induction h with
    | red h => exact .red ((reduce_iff xs _ _).mpr h)
    | refl => exact .refl _
    | symm _ ih => exact .symm ih
    | trans _ _ h k => exact .trans h k

private theorem dataStep (ds : Families d) (x : Term (d+n)) :
    Mixed.step (Library.ofFamilies ds).program x = Dispatch.step ds x := by
  let tag : Family d → Mixed.Instance d := fun f => ⟨⟨f.key.level.val, []⟩, f⟩
  have h := Mixed.data_step (ds.map tag) x
  simp only [List.map_map, Function.comp_def, tag] at h
  rw [show ds.map (fun x => x) = ds from List.map_id _] at h
  exact h

/-- Normality in the installed evaluator rules out a step in the raw
data relation used by the independent list computability example. -/
theorem normal (ds : Families d) {x : Term (d+n)}
    (nf : Mixed.Marked.Normal (Library.ofFamilies ds).program x) : Normal ds x := by
  intro y h
  apply nf (u := y)
  clear nf
  induction h with
  | root e => exact .root (by rwa [dataStep])
  | beta => exact .beta
  | piL _ ih => exact .piL ih
  | piR _ ih => exact .piR ih
  | lamL _ ih => exact .lamL ih
  | lamR _ ih => exact .lamR ih
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih

variable (l : Locals d n) (x y a : Term (d+n)) (u : Budget n)

local notation "blocks" => xs.map Mixed.Block.data
local notation "families" => xs.map Mixed.Instance.family

theorem checking :
    verdict (some (Mixed.Checker.check blocks l x a u)) = .accepted ↔
      RowTable.admit families = true ∧
        Checks (RowTable.signature families) (Convert families) l x a u := by
  rw [check_accepted, RowTable.admit_eq, RowTable.signature_eq, convert_eq,
    ← Mixed.admit_data, ← Mixed.signature_data]
  rfl

theorem equality :
    verdict (some (Mixed.Checker.equal blocks l x y a)) = .accepted ↔
      RowTable.admit families = true ∧ l.Valid (RowTable.signature families) (Convert families) ∧
      HasType d (Convert families) (l.context (RowTable.signature families)) x a ∧
      HasType d (Convert families) (l.context (RowTable.signature families)) y a ∧
      Convert families x y := by
  rw [equal_accepted, RowTable.admit_eq, RowTable.signature_eq, convert_eq,
    ← Mixed.admit_data, ← Mixed.signature_data]
  rfl

end RowDecision
