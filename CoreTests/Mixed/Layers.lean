import Linea.Core.Mixed.Validation

/-! A small Console uses two earlier specializations of the same Step.
Both Write fields are linear. Both carries a direct successor alongside
the payload so that a closed transition can use all its inputs. -/
namespace Linea.Core.Mixed.ConsoleTests

abbrev T (n : Nat) := Term (21+n)
def key (i : Fin 21) : Key 21 := ⟨i.val, i⟩
def bit {n : Nat} : T n := (key 0).term

private def bits : Family 21 where
  key := key 0
  arity := 0
  params := .nil
  index := none
  universeLevel := 0
  ctors := [⟨key 1, .result .none⟩, ⟨key 2, .result .none⟩]
  elim := key 3

structure Slots where
  family : Key 21
  done : Key 21
  read : Key 21
  write : Key 21
  both : Key 21
  elim : Key 21

def high : Slots := ⟨key 4, key 5, key 6, key 7, key 8, key 9⟩
def low : Slots := ⟨key 10, key 11, key 12, key 13, key 14, key 15⟩

def writeFields : Fields 21 false 1 :=
  .field .one bit (.field .one (.pi .one bit (.var 2)) (.result .none))

def response (s : Slots) (v : Nat) (fields := writeFields) : Family 21 where
  key := s.family
  arity := 1
  params := .snoc .nil (.univ v)
  index := none
  universeLevel := v
  ctors := [
    ⟨s.done, .field .one bit (.result .none)⟩,
    ⟨s.read, .field .one (.pi .one bit (.var 1)) (.result .none)⟩,
    ⟨s.write, fields⟩,
    ⟨s.both, .field .one bit (.field .one (.var 1) (.result .none))⟩]
  elim := s.elim
  primary := ⟨.one, some 0⟩

def layer : Layer 21 0 := ⟨⟨1, [0]⟩, 0, 0, [], none⟩

def console (result : Result 21 false 0) : Receiver 21 where
  id := ⟨2, []⟩
  key := key 16
  arity := 0
  params := .nil
  index := none
  level := 0
  methods := [⟨key 17, .one, result⟩]
  roll := key 18
  intros := [⟨key 19, 1⟩, ⟨key 20, 0⟩]

private def table (src dst : Family 21) (result : Result 21 false 0)
    (origin : Nat := 1) : Library 21 :=
  [.data ⟨⟨0, []⟩, bits⟩, .data ⟨⟨origin, [1]⟩, src⟩, .data ⟨layer.target, dst⟩,
    .codata (console result)]

def ds := table (response high 1) (response low 0) (.layer layer)

example : admit ds = true ∧ role ds 9 = some (.elim ⟨1, [1]⟩ .one 0) := by decide +kernel

-- The source must have the same origin, even at the expected height
-- with identical rows, signatures and eliminator mode.
example : demands (console (.layer layer)) =
    [⟨layer.target, ⟨1, [1]⟩, 0⟩, ⟨layer.target, layer.target, 0⟩] ∧
    load (table (response high 1) (response low 0) (.layer layer) 3) = false :=
  by decide +kernel

-- An eliminator answering at the source level is legal for Step alone.
private def wrongMode := { response high 1 with primary := .one }
example : admit (table wrongMode (response low 0) (.fixed bit)) = true ∧
    load (table wrongMode (response low 0) (.layer layer)) = false := by decide +kernel

-- The suffix mentions k even though its type reduces to Bit. The data
-- declarations still sort, but forwarding that annotation would use k
-- after the mapper has replaced it.
private def suffix : Fields 21 false 1 :=
  .field .one bit (.field .one (.pi .one bit (.var 2))
    (.field .zero (.app .zero (.lam .zero (.pi .one bit (.var 3)) (bit (n := 4))) (.var 0))
      (.result .none)))

private def dependentTable := table (response high 1 suffix) (response low 0 suffix)
example : admit (dependentTable (.fixed bit)) = true ∧
    load (dependentTable (.layer layer)) = false := by decide +kernel

-- A nullary destination for Write cannot account for either source field.
private def missingFields := table (response high 1) (response low 0 (.result .none))
example : admit (missingFields (.fixed bit)) = true ∧
    load (missingFields (.layer layer)) = false := by decide +kernel

-- Isolate support before typing. In this raw row slot 0 is the
-- continuation, slot 1 is the payload, and slot 2 is the carrier.
-- The erased suffix mentions just one earlier value and never X.
private def probe (i : Fin (21+3)) :=
  let fs : Fields 21 false 1 :=
    .field .one bit (.field .one (.pi .one bit (.var 2))
      (.field .zero (.var i) (.result .none)))
  let D := response low 0 fs
  (mark false 0 D ⟨low.write,fs⟩).isSome

example : probe 1 = true ∧ probe 0 = false := by decide +kernel

end Linea.Core.Mixed.ConsoleTests
