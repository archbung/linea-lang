import Linea.Core
import Linea.Core.Mixed.LibraryFacts

namespace DeclarationTests
open Linea.Core

-- Seven slots, deliberately sparse user names. The second family has
-- a uniform parameter p and one index, both of type Unit.
def unit : Family 7 :=
  ⟨⟨20, 0⟩, 0, .nil, none, 0, [⟨⟨9, 1⟩, .result .none⟩], ⟨33, 2⟩, .one, []⟩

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

def ds : Library 7 := Library.ofFamilies [unit, chain false]

theorem admitted : ds.admit = true := by decide +kernel

#guard ds.install.isSome
#guard (Checker.runTotal ds .empty (Dispatch.head 1) unit.key.term Budget.empty).isSome
#guard ds.resolve 42 == some 5
#guard ds.resolve 10 == none
#guard !(Library.load (Library.ofFamilies [unit, chain true]))
#guard !(Library.load (Library.ofFamilies [unit, { chain false with elim := ⟨9, 6⟩ }]))
#guard !(Library.load (Library.ofFamilies [unit, { chain false with elim := ⟨90, 5⟩ }]))
#guard !(Library.admit (Library.ofFamilies [unit, { chain false with primary := .zero }]))
#guard !(Library.admit (Library.ofFamilies [unit, { chain false with
  params := .snoc .nil (.var 3) }]))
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

theorem open_child : Mixed.step ds.program call = some (answer (.var 5)) := by
  decide +kernel
#guard Mixed.step ds.program call != some (answer (.var 6))
#guard Mixed.step ds.program call != some (answer (.var 1))
#guard Mixed.step ds.program (.app .zero (.app .zero base (.var 1)) node) == none
#guard Mixed.step ds.program (.app .one base node) == none
#guard Mixed.step ds.program (.app .one (.app .zero base (.var 1)) (.var 0)) == none

-- Lookup uses levels even when names are sparse. The owner is shared
-- with its constructors, but a constructor level selects no rule.
private theorem findChainRule : Dispatch.find ds.families 6 = some (chain false).rule :=
  Dispatch.found (ds := ds.families) (D := chain false) (by decide +kernel)
    (.tail _ (.head _)) (List.mem_cons_self ..)
#guard (Dispatch.find ds.families 5).isNone
#guard (Dispatch.find ds.families 0).isNone
#guard (Dispatch.find [unit] 6).isNone
#guard ((Dispatch.find ds.families 2).map fun r => (r.owner.key.name, r.key.name, r.scrut)) ==
  some (20, 33, .one)
#guard ((Dispatch.find [{unit with primary := .zero}] 2).map Rule.scrut) == some .zero

-- The field universe matters even at grade zero.
def box (u : Nat) : Family 3 :=
  ⟨⟨10, 0⟩, 0, .nil, none, u,
    [⟨⟨11, 1⟩, .field .zero (.univ 0) (.result .none)⟩], ⟨12, 2⟩, .one, []⟩
#guard Library.load (Library.ofFamilies [box 0])
#guard !(Library.admit (Library.ofFamilies [box 0]))
#guard Library.admit (Library.ofFamilies [box 1])

-- A generated choice shares both methods, then charges the tag.
def bit : Family 4 :=
  ⟨⟨3, 0⟩, 0, .nil, none, 0, [⟨⟨5, 1⟩, .result .none⟩, ⟨⟨7, 2⟩, .result .none⟩],
    ⟨9, 3⟩, .one, []⟩
def choice : Library 4 := Library.ofFamilies [bit]
theorem choiceAdmitted : choice.admit = true := by decide +kernel
def tag : Term (4+1) := .var (Slot.decl (d := 4) (n := 1) 1)
def select (x : Term (4+1)) : Term (4+1) :=
  let p := Term.lam .zero (bit.key.term (n := 1)) (bit.key.term (n := 2))
  .app .one (.app .one (.app .one (.app .zero bit.elim.term p) x) (.var 0)) tag

#guard Usage.check choice.signature (select (.var 0)) (Budget.single (0 : Fin 1))
#guard !Usage.check choice.signature (select tag) (Budget.single (0 : Fin 1))
#guard Mixed.step choice.program (select tag) == some tag

-- On a malformed table, do not fall through to the second rule
-- when the first rule has no matching constructor.
def shadow : Family 4 := { bit with key := ⟨101, 0⟩, ctors := [] }
def hidden : Library 4 := Library.ofFamilies [shadow, bit]
def visible : Library 4 := Library.ofFamilies [bit, shadow]
#guard !hidden.load && !visible.load
#guard (hidden.signature.choice 3).isNone && (visible.signature.choice 3).isSome
#guard (Mixed.step hidden.program (select tag)).isNone
#guard Mixed.step visible.program (select tag) == some tag
#guard ((Dispatch.find hidden.families 3).map fun r => r.owner.key.name) == some 101
#guard ((Dispatch.find visible.families 3).map fun r => r.owner.key.name) == some 3

-- Annotating a payload with the family at reversed parameters is
-- sortable. Only a child marker may introduce recursion.
def swapped : Family 3 :=
  ⟨⟨1, 0⟩, 2, .snoc (.snoc .nil (.univ 0)) (.univ 0), none, 0,
    [⟨⟨2, 1⟩, .field .one (.app .zero (.app .zero (.var 4) (.var 0)) (.var 1))
      (.result .none)⟩], ⟨3, 2⟩, .one, []⟩
#guard Library.load (Library.ofFamilies [swapped])
#guard !(Library.admit (Library.ofFamilies [swapped]))

namespace Negative

-- Empty and a constructor wrapping a function from its own family to Empty.
def empty : Family 5 := ⟨⟨8, 0⟩, 0, .nil, none, 0, [], ⟨9, 1⟩, .one, []⟩
def badKey : Key 5 := ⟨10, 2⟩
def wrapKey : Key 5 := ⟨11, 3⟩
def fn : Term (5+0) := .pi .one badKey.term (empty.key.term (n := 1))
def bad : Family 5 :=
  ⟨badKey, 0, .nil, none, 0, [⟨wrapKey, .field .many fn (.result .none)⟩], ⟨12, 4⟩, .one, []⟩
def blocks : Library 5 := Library.ofFamilies [empty, bad]
def branch : Term (5+0) :=
  .lam .many fn (.app .one (.var 0) (.app .many (wrapKey.term (n := 1)) (.var 0)))
def self : Term (5+0) :=
  .app .one (.app .zero bad.elim.term (.lam .zero badKey.term (empty.key.term (n := 1)))) branch
def loop : Term (5+0) := .app .one self (.app .many wrapKey.term self)

#guard blocks.load
#guard !blocks.admit
#guard !bad.annotations
#guard blocks.install.isNone
#guard (Checker.runTotal blocks .empty loop empty.key.term Budget.empty).isNone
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
theorem cycle : Mixed.step (n := 0) blocks.program loop = some (.app .many branch self) ∧
    Beta (.app .many branch self) loop := by
  exact ⟨by decide +kernel, .step⟩

end Negative
end DeclarationTests
