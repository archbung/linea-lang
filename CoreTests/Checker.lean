import CoreTests.Certificate

namespace CheckerTests
open Linea.Core Checker CertificateTests
open DeclarationTests (choice tag select)

-- The expected type needs one step and a final probe.
#guard verdict (tryCheck ds 1 locals x redex linear) == .exhausted
#guard verdict (tryCheck ds 2 locals x redex linear) == .accepted
#guard verdict (tryCheck ds 2 locals x (.univ 1) linear) == .rejected
#guard verdict (tryCheck ds 2 invalid x bad.weaken linear) == .rejected
#guard verdict (tryCheck ds 2 locals x bad.weaken linear) == .rejected
#guard verdict (tryCheck [DeclarationTests.box 0] 0 .empty (.univ 0) (.univ 1) Budget.empty)
  == .rejected

-- Even though the body ignores it, an erased argument needs a typing derivation.
def ignored (arg : Term (0+0)) : Term (0+0) :=
  .app .zero (.lam .zero (.univ 1) (.univ 0)) arg
#guard verdict (tryCheck ds 4 .empty (ignored (.univ 0)) (.univ 1) Budget.empty) == .accepted
#guard verdict (tryCheck ds 4 .empty (ignored (.univ 1)) (.univ 1) Budget.empty) == .rejected
#guard verdict (tryEqual ds 4 .empty (ignored (.univ 1)) (.univ 0) (.univ 1)) == .rejected
#guard verdict (tryEqual ds 4 .empty (ignored (.univ 0)) (.univ 0) (.univ 1)) == .accepted

def under (b : Term (0+1)) : Term (0+0) := .lam .zero (.univ 0) b
def arrow : Term (0+0) := .pi .zero (.univ 0) (.univ 1)
#guard verdict (tryEqual ds 4 .empty (under redex) (under (.univ 0)) arrow) == .accepted
#guard verdict (tryEqual ds 4 .empty (under redex) (under redex) (.univ 1)) == .rejected

def bit : Term (4+1) := DeclarationTests.bit.key.term
def test (v : Term (4+1)) := tryCheck choice.families 12 bits (select v) bit linear
#guard verdict (test (.var 0)) == .accepted
#guard verdict (test tag) == .rejected
#guard verdict (tryEqual choice.families 12 bits (select tag) tag bit) == .accepted
#guard verdict (tryEqual choice.families 12 bits (select (.var 0)) tag bit) == .rejected

-- Agreement on erased computation cannot repair an ill-formed cast target.
def unsorted : Term (0+1) := .app .zero (.lam .zero (.univ 1) (.univ 0)) (.univ 1)
#guard Replay.compare ds (.univ 0) unsorted ⟨[],[.beta]⟩
#guard !Certificate.verify ds locals x unsorted linear outline
  (.cast unsorted ⟨[],[.beta]⟩ .atom (.app (.lam .atom .atom) .atom))
#guard verdict (tryCheck ds 8 locals x unsorted linear) == .rejected
#guard verdict (tryEqual ds 0 locals x x (.univ 0)) == .exhausted
#guard verdict (tryEqual ds 8 invalid x x bad.weaken) == .rejected

-- Rejection excludes every certificate for this judgment.
theorem noPlan (r p) :
    Certificate.verify choice.families bits (select tag) bit linear r p ≠ true := by
  intro h
  exact rejected (r := test tag) (by decide +kernel) ((certificate_iff ..).mp ⟨r,p,h⟩)

end CheckerTests
