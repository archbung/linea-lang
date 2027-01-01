import CoreTests.Mixed.IndexedSteps
import CoreTests.Mixed.LayerSteps
import Linea.Core.LiteralSoundness
import Linea.Core.Mixed.Preservation

/-! Type the original applications by literal inference. The generated
eliminations contain motive redexes, so obtain the typing of their results
by preservation along the actual compiled paths. -/
namespace Linea.Core.Mixed.PreservationTests

section Inputs
variable {d n : Nat} {ds : Table d} {l : Locals d n} {x A : Term (d+n)}

private abbrev Valid (ds : Table d) (l : Locals d n) :=
  l.Valid (signature ds) (Conv (program ds))

private theorem inferred (ok : load ds = true) (v : Valid ds l)
    (h : Literal.infer (l.context (signature ds)) x = some A) :
    Typed ds (l.context (signature ds)) x A :=
  (Literal.infer_sound (S := signature ds) (C := Conv (program ds))
    (fun e p => e.subst p) (formedTypes ok) v h).1

private def sorted (ds : Table d) : {n : Nat} → Locals d n → Bool
  | _, .empty => true
  | _, .push l A => sorted ds l && match Literal.infer (l.context (signature ds)) A with
    | some (.univ _) => true
    | _ => false

private theorem valid (ok : load ds = true) (h : sorted ds l = true) : Valid ds l := by
  induction l with
  | empty => trivial
  | push l a ih =>
    rw [sorted, Bool.and_eq_true] at h
    obtain ⟨hl, ha⟩ := h
    split at ha <;> try contradiction
    exact ⟨ih hl, _, inferred ok (ih hl) ‹_›⟩

end Inputs

namespace Indexed
open IndexedTests
open Dispatch (applyArgs)

private theorem ok : load table = true := by decide +kernel

-- Use the open action fixture's ten slots. Its first two are for raw
-- mismatches. Here the observer uses the same nextIndex and i as intro.
private def locals : Locals 23 10 :=
  let outer : Locals 23 2 := .push (.push .empty nextType) indexKey.term
  let params := outer.push nextType.weaken.weaken |>.push (.pi .zero indexKey.term (.univ 0))
  let stepType : Term (23+4) :=
    .pi .zero indexKey.term (.pi .one (.app .zero (.var 1) (.var 0))
      (.pi .one (askKey.term (n := 6)) (applyArgs ((key 15).term (n := 7))
        [(.zero, .var 4), (.zero, .var 2), (.zero, .var 3), (.zero, .var 0)])))
  let args := params.push stepType |>.push indexKey.term |>.push (.app .zero (.var 2) (.var 0))
    |>.push askKey.term
  let replies : Term (23+8) :=
    .pi .one answerKey.term
      (.app .zero (.var 5) (.app .zero (.app .zero (.var 6) (.var 3)) (.var 0)))
  args.push replies |>.push answerKey.term

private theorem contextValid : Valid table locals := valid ok (by decide +kernel)

private def askAt : T :=
  applyArgs (key 20).term [(.zero, nextIndex), (.zero, current), (.one, producer)]
private def result : T := .app .zero (headAt 15 target) request
private def atRequest : T := .app .one (.app .zero eliminate request) (.app .one offered request)

private theorem input :
    Typed table (locals.context (signature table)) (.app .one askAt request) result :=
  inferred ok contextValid (by decide +kernel)

private theorem path : Steps (program table) (.app .one askAt request) atRequest := by
  have root : Step (program table) askAt expectedAction := .root (by decide +kernel)
  exact .snoc (.snoc .nil (.appL root)) .beta

example : Typed table (locals.context (signature table)) atRequest result :=
  Mixed.preserve ok contextValid input path

end Indexed

namespace Console
open ConsoleTests

private theorem ok : load ds = true := by decide +kernel

private def result {n} : T n := .app .zero low.family.term R

-- A state type in Type 1 returns the high Step instance. Elimination still
-- produces the low instance at Console in Type 0.
private def large : Locals 21 3 :=
  .push (.push (.push .empty (.univ 1))
    (.pi .one (.var 0) (.app .zero (high.family.term (n := 2)) (.var 1)))) (.var 1)
private theorem largeValid : Valid ds large := valid ok (by decide +kernel)
private def callback : T 3 := introAt 19 (.var 2) (.var 1)
private def mapped : T 3 :=
  eliminate high (.var 2) callback (writeMethod (.var 2) callback) (.app .one (.var 1) (.var 0))

private theorem highInput :
    Typed ds (large.context (signature ds))
      (observe (.app .one callback (.var 0))) result :=
  inferred ok largeValid (by decide +kernel)

private theorem highStep :
    Step (program ds) (observe (.app .one callback (.var 0))) mapped :=
  .root (by decide +kernel)

example : Typed ds (large.context (signature ds)) mapped result :=
  Mixed.preserve ok largeValid highInput (.snoc .nil highStep)

-- Ordinary literal comparison cannot eliminate motive redexes.
example : Literal.infer (large.context (signature ds)) mapped = none := by decide +kernel

-- Now the seed and receiver coincide. The path still wraps the stored
-- continuation, through a data contraction and two method applications.
private def small : Locals 21 1 := .push .empty R
private theorem smallValid : Valid ds small := valid ok (by decide +kernel)
private def start : T 1 := observe (.app .one g (.var 0))
private def finish : T 1 := write onBit (post g (continuation (.var 0)))

private theorem lowInput :
    Typed ds (small.context (signature ds)) start result :=
  inferred ok smallValid (by decide +kernel)

private theorem lowPath : Steps (program ds) start finish := by
  have introStep : Step (program ds) (n := 1) start
      (eliminate low R g (writeMethod R g) (.app .one transition (.var 0))) :=
    .root (by decide +kernel)
  have iota : Step (program ds) (n := 1)
      (eliminate low R g (writeMethod R g) (write onBit (continuation (.var 0))))
      (.app .one (.app .one (writeMethod R g) onBit) (continuation (.var 0))) :=
    .root (by decide +kernel)
  exact .snoc (.snoc (.snoc (.snoc (.snoc .nil introStep) (.appR .beta)) iota)
    (.appL .beta)) .beta

example : Typed ds (small.context (signature ds)) finish result :=
  Mixed.preserve ok smallValid lowInput lowPath

-- The local is linear in the supplied budget. This observation ignores it.
private def unpaid : T 1 := observe (roll (done off))

private theorem unpaidInput :
    Typed ds (small.context (signature ds)) unpaid result :=
  inferred ok smallValid (by decide +kernel)

private theorem unpaidStep : Step (program ds) unpaid (done off) :=
  .root (by decide +kernel)

example : Typed ds (small.context (signature ds)) (done off) result :=
  Mixed.preserve ok smallValid unpaidInput (.snoc .nil unpaidStep)

example : ¬ Usage.Demand (signature ds) unpaid (fun _ => .one) := by
  rw [← Usage.check_iff]
  decide +kernel

example : Usage.Demand (signature ds) unpaid (fun _ => .zero) := by
  rw [← Usage.check_iff]
  decide +kernel

end Console
end Linea.Core.Mixed.PreservationTests
