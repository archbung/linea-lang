import CoreTests.Declarations

namespace CertificateTests
open Linea.Core Certificate
open DeclarationTests (bit choice tag select)

def ds : Library 0 := []
def x : Term (0+1) := .var 0
def locals : Locals 0 1 := .push .empty (.univ 0)
def linear := Budget.single (0 : Fin 1)
def outline : Outline 0 1 := .push .empty .atom
def redex : Term (0+1) := .app .one (.lam .one (.univ 1) (.var 0)) (.univ 0)
def expand : Plan 0 1 :=
  .cast redex ⟨[],[.beta]⟩ .atom (.app (.lam .atom .atom) .atom)

theorem accepts : verify ds locals x redex linear outline expand = true := by decide +kernel
#guard !verify ds locals x redex linear outline .atom
#guard !verify ds locals x redex linear outline
  (.cast redex ⟨[],[.right .beta]⟩ .atom (.app (.lam .atom .atom) .atom))
#guard !Replay.compare ds.program x x ⟨[.beta],[.beta]⟩
#guard Replay.walk ds.program (.lam .one (.univ 0) redex) (.right .beta) ==
  some (.lam .one (.univ 0) (.univ 0) : Term (0+0))
#guard Replay.walk ds.program (.pi .zero (.univ 0) redex) (.right .beta) ==
  some (.pi .zero (.univ 0) (.univ 0) : Term (0+0))
#guard Replay.walk ds.program (.app .zero (.lam .one (.univ 1) x) (.univ 0) : Term (0+0)) .beta == none

-- Lookup alone accepts x at a function used as a type.
def bad : Term (0+0) := .lam .one (.univ 0) x
def invalid : Locals 0 1 := .push .empty bad
#guard synth ds (invalid.context ds.signature) x .atom == some bad.weaken
#guard !verify ds invalid x bad.weaken linear (.push .empty (.lam .atom .atom)) .atom
#guard !verify (Library.ofFamilies [DeclarationTests.box 0]) .empty (.univ 0) (.univ 1) Budget.empty .empty .atom

-- Both alternatives type-check. Only the first pair shares the exact use of x.
def bits : Locals 4 1 := .push .empty bit.key.term
def motive : Term (4+1) := .lam .zero bit.key.term (bit.key.term (n := 2))
def arm (i : Fin 4) : Plan 4 1 :=
  .cast (.app .zero motive (.var (Slot.decl i))) ⟨[],[.beta]⟩ .atom
    (.app (.lam .atom .atom) .atom)
def plan : Plan 4 1 :=
  .cast bit.key.term ⟨[.beta],[]⟩
    (.app (.app (.app (.app .atom (.lam .atom .atom)) (arm 1)) (arm 2)) .atom) .atom

def check (v : Term (4+1)) :=
  verify choice bits (select v) bit.key.term linear (.push .empty .atom) plan

theorem sharing : check (.var 0) = true ∧ check tag = false := by decide +kernel
#guard synth choice (bits.context choice.signature) (select tag) plan ==
  some (bit.key.term (n := 1))
#guard Replay.walk choice.program (select tag) .iota == some tag

end CertificateTests
