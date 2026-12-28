import Linea.Core

namespace DeclarationTests
open Linea.Core

-- Seven slots, deliberately sparse user names. The second family has
-- a uniform parameter p and one index, both of type Unit.
def unit : Family 7 :=
  ⟨⟨20, 0⟩, 0, .nil, none, 0, [⟨⟨9, 1⟩, .result .none⟩], ⟨33, 2⟩, true⟩

def chain (bad : Bool := false) : Family 7 where
  key := ⟨40, 3⟩
  arity := 1
  params := .snoc .nil unit.key.term
  index := some unit.key.term
  universeLevel := 0
  ctors := [
    ⟨⟨41, 4⟩, .result (.atTerm (.var 0))⟩,
    ⟨⟨42, 5⟩, .child .one (.atTerm (if bad then .univ 0 else .var 0))
      (.result (.atTerm (.var 1)))⟩]
  elim := ⟨90, 6⟩

def ds : Library 7 := [unit, chain false]

def program : Program 7 := ⟨ds, by decide +kernel⟩

#guard ds.install.isSome
#guard ds.resolve 42 == some 5
#guard ds.resolve 10 == none
#guard !(Library.load [unit, chain true])
#guard !(Library.load [unit, { chain false with elim := ⟨9, 6⟩ }])
#guard !(Library.load [unit, { chain false with elim := ⟨90, 5⟩ }])
#guard !(Library.admit [unit, { chain false with live := false }])
#guard !(Library.admit [unit, { chain false with
  params := .snoc .nil (.var 3) }])
#guard (chain false).methodGrade == .many

-- The child index comes from q on the constructor. The recursive
-- call carries p from the eliminator. Leave all seven inputs open.
abbrev T := Term (7+7)

def base : T := .app .many (.app .many
  (.app .zero (.app .zero (chain false).elim.term (.var 6)) (.var 4)) (.var 3)) (.var 2)
def node : T := .app .one (.app .zero (.var (Slot.decl (d := 7) (n := 7) 5)) (.var 5)) (.var 0)
def call : T := .app .one (.app .zero base (.var 1)) node
def answer (i : T) : T :=
  .app .one (.app .zero (.var 2) (.var 0)) (.app .one (.app .zero base i) (.var 0))

theorem open_child : program.step call = some (answer (.var 5)) := by
  decide +kernel
#guard Dispatch.step ds call != some (answer (.var 6))
#guard Dispatch.step ds call != some (answer (.var 1))
#guard Dispatch.step ds (.app .zero (.app .zero base (.var 1)) node) == none
#guard Dispatch.step ds (.app .one base node) == none
#guard Dispatch.step ds (.app .one (.app .zero base (.var 1)) (.var 0)) == none

-- The field universe matters even at grade zero.
def box (u : Nat) : Family 3 :=
  ⟨⟨10, 0⟩, 0, .nil, none, u,
    [⟨⟨11, 1⟩, .field .zero (.univ 0) (.result .none)⟩], ⟨12, 2⟩, true⟩
#guard Library.load [box 0]
#guard !(Library.admit [box 0])
#guard Library.admit [box 1]

-- A generated choice shares both methods, then charges the tag.
def bit : Family 4 :=
  ⟨⟨3, 0⟩, 0, .nil, none, 0, [⟨⟨5, 1⟩, .result .none⟩, ⟨⟨7, 2⟩, .result .none⟩],
    ⟨9, 3⟩, true⟩
def choice : Program 4 := ⟨[bit], by decide +kernel⟩
def tag : Term (4+1) := .var (Slot.decl (d := 4) (n := 1) 1)
def select (x : Term (4+1)) : Term (4+1) :=
  let p := Term.lam .zero (bit.key.term (n := 1)) (bit.key.term (n := 2))
  .app .one (.app .one (.app .one (.app .zero bit.elim.term p) x) (.var 0)) tag

#guard Usage.check choice.signature (select (.var 0)) (Budget.single (0 : Fin 1))
#guard !Usage.check choice.signature (select tag) (Budget.single (0 : Fin 1))
#guard choice.step (select tag) == some tag

-- Annotating a payload with the family at reversed parameters is
-- sortable. Only a child marker may introduce recursion.
def swapped : Family 3 :=
  ⟨⟨1, 0⟩, 2, .snoc (.snoc .nil (.univ 0)) (.univ 0), none, 0,
    [⟨⟨2, 1⟩, .field .one (.app .zero (.app .zero (.var 4) (.var 0)) (.var 1))
      (.result .none)⟩], ⟨3, 2⟩, true⟩
#guard Library.load [swapped]
#guard !(Library.admit [swapped])

namespace Negative

-- Empty and a constructor wrapping a function from its own family to Empty.
def empty : Family 5 := ⟨⟨8, 0⟩, 0, .nil, none, 0, [], ⟨9, 1⟩, true⟩
def badKey : Key 5 := ⟨10, 2⟩
def wrapKey : Key 5 := ⟨11, 3⟩
def fn : Term (5+0) := .pi .one badKey.term (empty.key.term (n := 1))
def bad : Family 5 :=
  ⟨badKey, 0, .nil, none, 0, [⟨wrapKey, .field .many fn (.result .none)⟩], ⟨12, 4⟩, true⟩
def blocks : Library 5 := [empty, bad]
def branch : Term (5+0) :=
  .lam .many fn (.app .one (.var 0) (.app .many (wrapKey.term (n := 1)) (.var 0)))
def self : Term (5+0) :=
  .app .one (.app .zero bad.elim.term (.lam .zero badKey.term (empty.key.term (n := 1)))) branch
def loop : Term (5+0) := .app .one self (.app .many wrapKey.term self)

#guard blocks.load
#guard !blocks.admit
#guard !bad.annotations
#guard blocks.install.isNone
#guard Usage.check blocks.signature loop (Budget.empty (n := 0))

abbrev Has := @HasType 5 (betaConversion 5) 0 blocks.types
def motive : Term (5+0) := .lam .zero badKey.term (empty.key.term (n := 1))
def wanted : Term (5+0) := .pi .many fn
  (.app .zero motive.weaken (.app .many (wrapKey.term (n := 1)) (.var 0)))
def out : Term (5+0) := .pi .one badKey.term (.app .zero motive.weaken (.var 0))

theorem loads : blocks.load = true := by decide +kernel

theorem checked {t a : Term (5+0)} (h : Literal.infer blocks.types t = some a) :
    Has t a := Library.check_term loads h _

theorem constant {a b f x : Term (5+0)} {q} (ha : Has a (.univ 0))
    (hb : Literal.infer blocks.types b = some (.univ 0))
    (hf : Has f (.pi q a b.weaken)) (hx : Has x a) : Has (.app q f x) b := by
  have sort := Library.check_term loads hb (Literal.literal 5)
  have ext := Literal.transport (betaConversion 5) (Literal.weaken sort a)
  have h := HasType.app ha ext hf hx
  rwa [Term.instantiate_weaken] at h

theorem typed : Has loop empty.key.term := by
  have actual : Has branch (.pi .many fn (empty.key.term (n := 1))) := checked rfl
  have method : Has branch wanted :=
    .conv actual (checked (a := .univ 0) rfl) (Beta.pi .refl (.symm .step))
  have partialType : Has (.app .zero bad.elim.term motive) (.pi .one wanted out.weaken) :=
    checked rfl
  have body : Has self out := constant (checked rfl) rfl partialType method
  have u : Has self fn := .conv body (checked (a := .univ 0) rfl) (Beta.pi .refl .step)
  have packed : Has (.app .many wrapKey.term self) badKey.term :=
    constant (checked rfl) rfl (checked rfl) u
  exact constant (checked rfl) rfl u packed

-- ι followed by β returns to the original call.
theorem cycle : Dispatch.step (n := 0) blocks loop = some (.app .many branch self) ∧
    Beta (.app .many branch self) loop := by
  exact ⟨by decide +kernel, .step⟩

end Negative
end DeclarationTests
