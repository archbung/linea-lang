import Linea.Core.Mixed.Decision
import CoreTests.Checker

namespace AgreementTests
open Linea.Core Linea.Core.Mixed.Checker Linea.Core.Mixed.Certificate
open CertificateTests (ds locals x redex linear outline expand bits plan invalid bad)
open CheckerTests (bit unsorted)
open DeclarationTests (box choice tag select)

-- An open variable has the proposed type after a cast. Missing that cast
-- or exhausting a bounded search cannot refute either judgment.
#guard !verify ds locals x redex linear outline .atom
#guard verify ds locals x redex linear outline expand
#guard verdict (tryCheck ds 1 locals x redex linear) == .exhausted
#guard verdict (some (check ds locals x redex linear)) == .accepted
#guard !verifyEqual ds locals x x redex outline expand .atom ⟨[],[]⟩
#guard verifyEqual ds locals x x redex outline expand expand ⟨[],[]⟩
#guard verdict (tryEqual ds 1 locals x x redex) == .exhausted
#guard verdict (some (equal ds locals x x redex)) == .accepted

-- The generated selector returns the tag in one step. One arm fails
-- the linear budget, which matters for checking but not typed conversion.
#guard !verify choice bits (select tag) bit linear (.push .empty .atom) plan
#guard verdict (some (check choice bits (select tag) bit linear)) == .rejected
#guard !verifyEqual choice bits (select tag) tag bit
  (.push .empty .atom) plan .atom ⟨[.beta],[]⟩
#guard verifyEqual choice bits (select tag) tag bit
  (.push .empty .atom) plan .atom ⟨[.iota],[]⟩
#guard verdict (some (equal choice bits (select tag) tag bit)) == .accepted

-- Substituting the free bit for the tag in that arm repairs usage but
-- changes the result. The same typing plans still succeed.
#guard verify choice bits (select (.var 0)) bit linear (.push .empty .atom) plan
#guard verdict (some (check choice bits (select (.var 0)) bit linear)) == .accepted
#guard !verifyEqual choice bits (select (.var 0)) tag bit
  (.push .empty .atom) plan .atom ⟨[.iota],[]⟩
#guard verdict (some (equal choice bits (select (.var 0)) tag bit)) == .rejected

-- Raw conversion can discard an ill-typed argument on either side.
def application : Plan 0 1 := .app (.lam .atom .atom) .atom
#guard Mixed.Replay.compare (Mixed.program ds) (.univ 0) unsorted ⟨[],[.beta]⟩
#guard !verifyEqual ds locals (.univ 0) unsorted (.univ 1) outline .atom application ⟨[],[.beta]⟩
#guard verdict (some (equal ds locals (.univ 0) unsorted (.univ 1))) == .rejected
#guard !verifyEqual ds locals unsorted (.univ 0) (.univ 1) outline application .atom ⟨[.beta],[]⟩
#guard verdict (some (equal ds locals unsorted (.univ 0) (.univ 1))) == .rejected

-- Matching endpoints still require the supplied type and a valid telescope.
#guard !verifyEqual ds locals x x (.univ 1) outline .atom .atom ⟨[],[]⟩
#guard verdict (some (equal ds locals x x (.univ 1))) == .rejected
#guard !verifyEqual ds invalid x x bad.weaken (.push .empty (.lam .atom .atom)) .atom .atom ⟨[],[]⟩
#guard verdict (some (equal ds invalid x x bad.weaken)) == .rejected

-- This table loads but fails admission, even for a query using no slots.
#guard !verifyEqual (Library.ofFamilies [box 0]) .empty (.univ 0) (.univ 0) (.univ 1) .empty .atom .atom ⟨[],[]⟩
#guard verdict (some (equal (Library.ofFamilies [box 0]) .empty (.univ 0) (.univ 0) (.univ 1))) == .rejected

end AgreementTests
