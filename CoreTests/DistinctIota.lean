import Linea.Core.UsagePreservation

namespace DistinctIotaTests
open Linea.Core Dispatch Usage

-- The first constructor takes three fields with the same grades as the
-- eliminator's erased motive and two alternative methods.
def table (ctor : Key 4) : Families 4 :=
  [⟨⟨0,0⟩, 0, .nil, none, 1,
    [⟨ctor, .field .zero (.univ 0) (.field .one (.univ 0)
      (.field .one (.univ 0) (.result .none)))⟩, ⟨⟨2,2⟩, .result .none⟩],
    ⟨3,3⟩, .one, []⟩]

abbrev T := Term (4+1)
abbrev x : T := .var 0
abbrev u : T := .univ 0
abbrev linear := Budget.single (0 : Fin 1)

def pair (f y : T) : T := .app .one (.app .one (.app .zero f u) y) y
def redex (j : Fin 4) (method field : T) : T :=
  .app .one (pair (head 3) method) (pair (head j) field)

-- The external name repeats. Raw dispatch still preserves the linear
-- local shared by the two methods.
def repeated := table ⟨3,1⟩

theorem distinctLevels :
    repeated.load = false ∧ ¬ (repeated.entries.map (fun e => e.1.name)).Nodup ∧
    (repeated.flatMap keys).Nodup ∧
    step repeated (redex 1 x u) = some (pair x u) ∧
    Demand repeated.signature (redex 1 x u) linear ∧ Demand repeated.signature (pair x u) linear := by
  have nd : (repeated.flatMap keys).Nodup := by decide +kernel
  have e : step repeated (redex 1 x u) = some (pair x u) := rfl
  have h : Demand repeated.signature (redex 1 x u) linear :=
    (check_iff ..).mp (by decide +kernel)
  exact ⟨by decide +kernel, by decide +kernel, nd, e, h, (distinctIota nd e).2 h⟩

-- All names are distinct. Reusing level 3 hides the two simultaneous
-- uses of x as constructor fields until the root contracts.
def collision := table ⟨1,3⟩

theorem distinctNames :
    (collision.entries.map (fun e => e.1.name)).Nodup ∧ ¬ (collision.flatMap keys).Nodup ∧
    step collision (redex 3 u x) = some (pair u x) ∧
    Demand collision.signature (redex 3 u x) linear ∧ ¬ Demand collision.signature (pair u x) linear := by
  rw [← check_iff, ← check_iff]
  decide +kernel

-- With the same names and separate levels, the duplicate fails up front.
#guard !check (table ⟨1,1⟩).signature (redex 1 u x) linear

end DistinctIotaTests
