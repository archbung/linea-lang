import Linea.Core.Mixed.Numerals
import CoreTests.Prelude
import CoreTests.Normalization

namespace Tests.Numerals
open Linea.Core Checker

-- The two layouts have different levels and different numbers of eliminators.
private def compact : NatShape 38 :=
  ⟨⟨9,9⟩, ⟨10,10⟩, ⟨11,11⟩, (⟨12,12⟩,.one), [], 0⟩

open NormalizationTests in
theorem exactCompact (t : Term 38) :
    (∃ k, compact.run mixed t = some k) ↔ Judgment mixed .empty t (g 9) Budget.empty :=
  compact.succeeds ⟨_,.tail _ (.tail _ (.tail _ (.head _))),rfl⟩

private def shape : NatShape Prelude.width :=
  ⟨⟨13,13⟩, ⟨14,14⟩, ⟨15,15⟩, (⟨16,16⟩,.one), [(⟨17,17⟩,.many)], 0⟩

open Prelude
private abbrev global := @Prelude.g 0

#guard shape.typeTerm == global "Nat"
#guard Term.var shape.z == global "Nat.Zero"
#guard Term.var shape.s == global "Nat.Succ"
#guard shape.run families (.app .one (global "Nat.Succ") (global "Nat.Zero")) == some 1
#guard shape.run families (global "Bit.Off") == none
#guard shape.run families (.app .one (.lam .one (global "Nat") (g (n := 1) "Nat.Zero"))
  (global "Nat.Zero")) == none

end Tests.Numerals
