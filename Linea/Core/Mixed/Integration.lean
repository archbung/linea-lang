import Linea.Core.Mixed.Extension
import Linea.Core.Mixed.Laws
import Linea.Core.Mixed.Separation
import Linea.Core.Mixed.Total

/-! Load suffices for compilation, joining and rigid-head inversion.
These are candidate rules. The installed Core never reads this table. -/
namespace Linea.Core.Mixed
variable {d n : Nat} {ds : Table d}

def program (ds : Table d) : Program d :=
  (compile (catalog ds) ds).getD []

def ready (ds : Table d) : Bool :=
  admit ds && (compile (catalog ds) ds).isSome && separated (program ds)

theorem generated (ok : load ds = true) :
    compile (catalog ds) ds = some (program ds) := by
  obtain ⟨p,h⟩ := compile_total ok
  rw [program,h]
  rfl

theorem disjoint (ok : load ds = true) : separated (program ds) = true :=
  compiled_separated (ordered ok) (generated ok)

theorem ready_eq (ds : Table d) : ready ds = admit ds := by
  cases h : admit ds with
  | false => simp [ready,h]
  | true =>
    have ok := loaded h
    rw [ready, h, generated ok, disjoint ok]
    rfl

theorem data_step (xs : Catalog d) (x : Term (d+n)) :
    step (program (xs.map Block.data)) x = Dispatch.step (xs.map Instance.family) x := by
  rw [program, compile_data]
  exact step_dataProgram _ x

theorem join_loaded (ok : load ds = true) {x y : Term (d+n)}
    (h : Conv (program ds) x y) :
    ∃ z, Steps (program ds) x z ∧ Steps (program ds) y z :=
  h.join (disjoint ok)

end Linea.Core.Mixed
