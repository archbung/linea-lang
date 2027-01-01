import Linea.Core

namespace GenerateTests
open Linea.Core

-- No empty-block exception and no room for a third head.
def empty : Family 3 := ⟨⟨51,0⟩,0,.nil,none,0,[],⟨19,1⟩,.one,[]⟩
def generated (D : Family d) (w z : Nat) : Library d :=
  Library.ofFamilies (D.generate w z).toList
#guard (generated empty 71 51).admit
#guard !(generated empty 51 17).allocated
#guard (generated empty 71 12).resolve 12 == none
#guard (generated {empty with elim := ⟨19,2⟩} 71 12).isEmpty

-- An erased-only indexed input retains its constructor and first key.
def based (name : Nat) : Family 5 :=
  ⟨⟨name,0⟩,2,.snoc (.snoc .nil (.univ 0)) (.var 0),some (.var 1),0,
   [⟨⟨72,1⟩,.result (.atTerm (.var 0))⟩],⟨12,2⟩,.zero,[]⟩

def test (name : Nat) : Bool :=
  let ds := generated (based name) 8 33
  ds.admit && ds.entries.map (fun e => e.1.name) == [name,72,12,8,33] &&
    (List.finRange 5).map (fun i => (Mixed.lookup ds.program i).map Mixed.Code.grade) ==
      [none,none,some .one,some .many,some .zero]
#guard test 0 && test 109
#guard !(generated (based 0) 8 8).allocated
#guard (generated {based 0 with elim := ⟨12,3⟩} 8 33).isEmpty

-- A single erased field still counts as a field.
def box : Family 4 :=
  ⟨⟨60,0⟩,1,.snoc .nil (.univ 0),none,0,
   [⟨⟨7,1⟩,.field .zero (.var 0) (.result .none)⟩],⟨42,2⟩,.one,[]⟩
#guard (generated box 80 4).admit && ((generated box 80 4).resolve 4).isNone

end GenerateTests
