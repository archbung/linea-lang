import Linea.Core.Mixed.TotalEvaluation
import CoreTests.Checker
import CoreTests.Normalization
import CoreTests.PartialEliminator
import CoreTests.Prelude

/-! Exercise decisions and source evaluation on the same scoped inputs. -/
namespace Tests.Total
open Linea.Core Checker
variable {d n : Nat}

private def returns (ds : Library d) (l : Locals d n) (t a : Term (d+n))
    (u : Budget n) (expected : Term (d+n)) : Bool :=
  @decide _ (check ds l t a u) && @decide _ (equal ds l t expected a) &&
    (runTotal ds l t a u).any (fun r => r.value == expected)

-- Even reflexivity requires a valid context and a typing at the proposed type.
private def invalidAt (ds : Library d) (l : Locals d n) (t a : Term (d+n))
    (u : Budget n) : Bool :=
  !@decide _ (check ds l t a u) && !@decide _ (equal ds l t t a) &&
    (runTotal ds l t a u).isNone

section
open CertificateTests CheckerTests

-- The local is unused. Checking only the variables encountered would miss it.
#guard returns ds locals (.univ 0) (.univ 1) Budget.empty (.univ 0)
#guard invalidAt ds invalid (.univ 0) (.univ 1) Budget.empty
#guard invalidAt ds locals x unsorted linear
#guard returns ds .empty (under redex) arrow Budget.empty (under (.univ 0))
#guard returns ds .empty (ignored (.univ 0)) (.univ 1) Budget.empty (.univ 0)
#guard invalidAt ds .empty (ignored (.univ 1)) (.univ 1) Budget.empty
#guard !@decide _ (equal ds .empty (.univ 0) (ignored (.univ 1)) (.univ 1))
#guard !@decide _ (equal ds .empty (ignored (.univ 1)) (.univ 0) (.univ 1))

-- One probe misses the β step's result. Neither bounded answer refutes typing.
#guard verdict (tryCheck ds 1 locals x redex linear) == .exhausted
#guard verdict (tryEqual ds 1 locals x x redex) == .exhausted
#guard returns ds locals x redex linear x
#guard match check ds .empty (ignored (.univ 0)) (.univ 1) Budget.empty with
  | .isFalse _ => false
  | .isTrue h => (evaluate 1 h).isNone &&
      (evaluate 2 h).any (fun r => r.value == (evaluateTotal h).value)
end

#guard invalidAt DeclarationTests.hidden .empty (.univ 0) (.univ 1) Budget.empty

-- A typed loop in a table which loads but fails admission, then an ill-typed
-- loop in an admitted table. Neither may be normalized before validation.
open DeclarationTests.Negative in
#guard invalidAt blocks .empty loop empty.key.term Budget.empty
open PartialEliminatorTests in
#guard invalidAt ds .empty call unit.key.term Budget.empty

-- Every family and constructor head in the prelude at its generated type.
#guard
  let ds := Prelude.families
  let head := fun (key : Key Prelude.width) =>
    let i := key.level.rev
    returns ds .empty (.var i) (ds.types i) Budget.empty (.var i)
  ds.length == 12 && ds.families.length == 12 &&
    ds.families.all fun f => head f.key && f.ctors.all fun c => head c.key

section
open NormalizationTests NormalizationTests.Indexed
local infixl:70 " ·₀ " => Term.app Grade.zero
local infixl:70 " ·₁ " => Term.app Grade.one

private def select (x y b : T 1) : T 1 :=
  g 8 ·₀ (.lam .zero (g 5) (g (n := 2) 9)) ·₁ x ·₁ y ·₁ b

-- A literal tag picks the first arm in both cases. Only one pair shares x.
private def natLocal : Locals 38 1 := .push .empty (g 9)
private def missing := select (.var 0) one (g 6)
#guard returns mixed natLocal (select (.var 0) (.var 0) (g 6)) (g 9) (Budget.single 0) (.var 0)
#guard @decide _ (equal mixed natLocal missing (.var 0) (g 9))
#guard !@decide _ (check mixed natLocal missing (g 9) (Budget.single 0))
#guard (runTotal mixed natLocal missing (g 9) (Budget.single 0)).isNone
#guard returns mixed natLocal missing (g 9) (fun _ => .many) (.var 0)

-- Both identities compute to zero. The erased binder cannot be read at runtime.
private def identity (q : Grade) : T 0 := .app q (.lam q (g 9) (.var 0)) zero
#guard returns mixed .empty (identity .one) (g 9) Budget.empty zero
#guard @decide _ (equal mixed .empty (identity .zero) zero (g 9))
#guard !@decide _ (check mixed .empty (identity .zero) (g 9) Budget.empty)
#guard (runTotal mixed .empty (identity .zero) (g 9) Budget.empty).isNone

-- A : Type. Change just the tag computing the erased length of Vec A.
private def types : Locals 38 1 := .push .empty (.univ 0)
private def nil : T 1 := g 27 ·₀ .var 0
private def vec (b : T 1) := g 26 ·₀ .var 0 ·₀ select zero one b
#guard verdict (tryCheck mixed 3 types nil (vec (g 6)) Budget.empty) == .exhausted
#guard verdict (tryCheck mixed 3 types nil (vec (g 7)) Budget.empty) == .exhausted
#guard returns mixed types nil (vec (g 6)) Budget.empty nil
#guard invalidAt mixed types nil (vec (g 7)) Budget.empty

-- n : Nat, k : Fin n. An unknown length cannot be replaced with zero.
private def indexed : Locals 38 2 := .push (.push .empty (g 9)) (fin (.var 0))
#guard returns mixed indexed (.var 0) (fin (.var 1)) (Budget.single 0) (.var 0)
#guard invalidAt mixed indexed (.var 0) (fin zero) (Budget.single 0)
#guard returns mixed .empty (count value) countType Budget.empty one
#guard !@decide _ (equal mixed .empty (count value) zero (g 9))
#guard match runTotal mixed .empty (count value) (g 9) Budget.empty with
  | none => false
  | some r => readNat (Slot.decl 10) (Slot.decl 11) r.value == some 1 &&
      (readNat 10 11 r.value).isNone  -- Raw declaration levels miss both constructors.
end

section
open NormalizationTests.Outside

-- The right child has index f x. Replacing its neutral scrutinee with
-- a point exposes a second generated reduction in this unrelated table.
#guard returns ds locals call expected (fun _ => .many) (invoke fx r)
#guard returns ds locals (call.subst replace) (expected.subst replace) (fun _ => .many) fx
end

end Tests.Total
