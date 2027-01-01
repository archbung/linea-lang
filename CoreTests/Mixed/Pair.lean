import Linea.Core.Mixed.Validation

/-! The source returns an ordinary Pair. Only its second parameter
changes level when the seed is large. -/
namespace Linea.Core.Mixed.PairTests

def key (i : Fin 16) : Key 16 := ⟨100 + i.val, i⟩
def unit : Family 16 :=
  ⟨key 0, 0, .nil, none, 0, [⟨key 1, .result .none⟩], key 2, .one, []⟩

def pair (f c e : Fin 16) (v : Nat) (negative : Bool) : Family 16 :=
  let second : Term (16+3) :=
    if negative then .pi .one (.var 1) (.var 3) else .var 1
  ⟨key f, 2, .snoc (.snoc .nil (.univ 0)) (.univ v), none, v,
    [⟨key c, .field .one (.var 1) (.field .one second (.result .none))⟩],
    key e, ⟨.one, some 0⟩, []⟩

def pairRef : Layer 16 1 := ⟨⟨1,[0,0]⟩, 1, 1, [.var 0], none⟩

def source (next : Result 16 false 1) : Receiver 16 :=
  ⟨⟨2,[0]⟩, key 9, 1, .snoc .nil (.univ 0), none, 0,
    [⟨key 10, .one, next⟩, ⟨key 11, .one, .fixed (key 0).term⟩,
     ⟨key 12, .many, .direct .none⟩], key 13, [⟨key 14,0⟩, ⟨key 15,1⟩]⟩

def table (r : Receiver 16) (negative := false) : Library 16 :=
  [.data ⟨⟨0,[]⟩,unit⟩, .data ⟨⟨1,[0,0]⟩, pair 3 4 5 0 negative⟩,
   .data ⟨⟨1,[0,1]⟩, pair 6 7 8 1 negative⟩, .codata r]

def ds := table (source (.layer pairRef))

example : admit ds = true ∧ (choice ds 13).map (fun c => (c.erased, c.extra)) = some (1,1) :=
  by decide +kernel

-- The equal tuple entries at the target do not license changing slot 0.
example : load (table (source (.layer { pairRef with levelSlot := 0 }))) = false ∧
    load (table (source (.layer { pairRef with carrier := 0 }))) = false := by decide +kernel

-- A Sink field X → A is legal in data. It cannot be mapped with S → R.
example : admit (table (source (.fixed (.var 0))) true) = true ∧
    load (table (source (.layer pairRef)) true) = false := by decide +kernel

-- An ordinary result cannot smuggle the receiver through a fixed type.
example : load (table (source (.fixed (.app .zero (key 9).term (.var 0))))) = false ∧
    load (table (source (.request .zero (.app .zero (key 9).term (.var 0))
      (.direct .none)))) = false := by decide +kernel

example : load (table { source (.layer pairRef) with intros := [⟨key 14,0⟩,⟨key 15,0⟩] }) = false ∧
    load (table { source (.layer pairRef) with roll := key 12 }) = false := by decide +kernel

end Linea.Core.Mixed.PairTests
