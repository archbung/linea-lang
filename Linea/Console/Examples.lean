import Linea.Console.Machine

namespace Linea.Console
open Core Core.Checker Core.Dispatch
variable {d : Nat} {ds : Library d}

namespace Program
variable {m : Program ds}

/-- One-step equations for the examples, stated independently of the driver.
The state after Ok distinguishes echo from copy. -/
structure Equations (m : Program ds) where
  haveByte : UInt8 → Term d
  halt : Outcome → Term d
  onRead : Term d
  onWrite : Term d
  afterOk : Term d
  beginRead : m.Shows m.start (.read onRead)
  got (b) : Returns (ds := ds) (call onRead (m.port.answer.put (.got b))) (haveByte b)
  eof : Returns (ds := ds) (call onRead (m.port.answer.put .eof)) (halt .ended)
  failed : Returns (ds := ds) (call onRead (m.port.answer.put .failed)) (halt .readFailed)
  write (b) : m.Shows (haveByte b) (.write b onWrite)
  ok : Returns (ds := ds) (call onWrite (m.port.ack.put .ok)) afterOk
  refused : Returns (ds := ds) (call onWrite (m.port.ack.put .refused)) (halt .writeFailed)
  unknown : Returns (ds := ds) (call onWrite (m.port.ack.put .unknown)) (halt .uncertain)
  done (o) : m.Shows (halt o) (.done o)

namespace Equations
variable (h : Equations m) (b : UInt8)
include h

theorem pending : m.script m.first [.read (.got b)] = some (.writing b) :=
  (m.script_iff ..).mpr (.more h.beginRead .read (h.got b) (.stop (h.write b)))

theorem errors :
    m.script m.first [.read .failed] = some (.returned .readFailed) ∧
    m.script m.first [.read (.got b), .write b .refused] = some (.returned .writeFailed) ∧
    m.script m.first [.read (.got b), .write b .unknown] = some (.returned .uncertain) :=
  ⟨(m.script_iff ..).mpr (.more h.beginRead .read h.failed (.stop (h.done _))),
   (m.script_iff ..).mpr (.more h.beginRead .read (h.got b)
     (.more (h.write b) .write h.refused (.stop (h.done _)))),
   (m.script_iff ..).mpr (.more h.beginRead .read (h.got b)
     (.more (h.write b) .write h.unknown (.stop (h.done _))))⟩

theorem empty : m.script m.first [.read .eof] = some (.returned .ended) :=
  (m.script_iff ..).mpr (.more h.beginRead .read h.eof (.stop (h.done _)))

theorem echo (e : h.afterOk = h.halt .success) :
    m.script m.first [.read (.got b), .write b .ok] = some (.returned .success) :=
  (m.script_iff ..).mpr (.more h.beginRead .read (h.got b)
    (.more (h.write b) .write h.ok (e.symm ▸ History.stop (h.done .success))))

def exchanges : List UInt8 → List Event
  | [] => []
  | x :: xs => .read (.got x) :: .write x .ok :: exchanges xs

theorem copy (e : h.afterOk = m.start) (bytes : List UInt8) (es : List Event) (out : Endpoint)
    (tail : m.script m.first es = some out) :
    m.script m.first (exchanges bytes ++ es) = some out := by
  rw [m.script_iff] at tail ⊢
  induction bytes with
  | nil => exact tail
  | cons x xs ih =>
    exact .more h.beginRead .read (h.got x) (.more (h.write x) .write h.ok (e.symm ▸ ih))

theorem copyUntilEOF (e : h.afterOk = m.start) (bytes : List UInt8) :
    m.script m.first (exchanges bytes ++ [.read .eof]) = some (.returned .ended) :=
  h.copy e bytes _ _ h.empty

end Equations
end Program
end Linea.Console
