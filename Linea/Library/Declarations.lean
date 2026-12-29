import Linea.Core.Admission

/-! The standard families over a single declaration prefix. A reference
denotes a declaration, independent of the number of surrounding locals. -/
namespace Linea.Library
open Core

inductive Ref where
  | empty | absurd
  | unit | star | unitElim
  | bit | off | on | bitElim
  | nat | zero | succ | natElim
  | pair | mkPair | pairElim
  | sigma | pack | split
  | id | refl | j
  | list | nil | cons | listElim
  | vec | vnil | vcons | vecElim
  | fin | fzero | fsucc | finElim
  | tree | tip | fork | treeElim

abbrev size := 38

/-- The standard allocation uses declaration order for both names and levels. -/
def Ref.key (r : Ref) : Key size :=
  ⟨r.ctorIdx, r.ctorIdx, by cases r <;> decide⟩

def Ref.term (r : Ref) : Term (size+n) := r.key.term

/-- Build references and annotations with the same allocation. The checker
requires Nat to precede Vec, Fin and Tree. -/
def blocks (key : Ref → Key size) : Core.Library size :=
  let element : Parameters size 1 := .snoc .nil (.univ 0)
  let nullary : Fields size false 0 := .result .none
  let nat := key .nat
  let succ := key .succ
  [⟨key .empty, 0, .nil, none, 0, [], key .absurd, true⟩,
   ⟨key .unit, 0, .nil, none, 0, [⟨key .star, nullary⟩], key .unitElim, true⟩,
   ⟨key .bit, 0, .nil, none, 0, [⟨key .off, nullary⟩, ⟨key .on, nullary⟩], key .bitElim, true⟩,
   ⟨nat, 0, .nil, none, 0,
     [⟨key .zero, nullary⟩, ⟨succ, .child .one .none (.result .none)⟩], key .natElim, true⟩,
   ⟨key .pair, 2, .snoc element (.univ 0), none, 0,
     [⟨key .mkPair, .field .one (.var 1) (.field .one (.var 1) (.result .none))⟩],
     key .pairElim, true⟩,
   ⟨key .sigma, 2, .snoc element (.pi .zero (.var 0) (.univ 0)), none, 0,
     [⟨key .pack, .field .one (.var 1)
       (.field .one (.app .zero (.var 1) (.var 0)) (.result .none))⟩], key .split, true⟩,
   -- Based identity erases both the endpoint and the proof scrutinized by J.
   ⟨key .id, 2, .snoc element (.var 0), some (.var 1), 0,
     [⟨key .refl, .result (.atTerm (.var 0))⟩], key .j, false⟩,
   ⟨key .list, 1, element, none, 0,
     [⟨key .nil, .result .none⟩,
      ⟨key .cons, .field .one (.var 0) (.child .one .none (.result .none))⟩],
     key .listElim, true⟩,
   ⟨key .vec, 1, element, some nat.term, 0,
     [⟨key .vnil, .result (.atTerm (key .zero).term)⟩,
      ⟨key .vcons, .field .zero nat.term (.field .one (.var 1)
        (.child .one (.atTerm (.var 1)) (.result (.atTerm (.app .one succ.term (.var 2))))))⟩],
     key .vecElim, true⟩,
   ⟨key .fin, 0, .nil, some nat.term, 0,
     [⟨key .fzero, .field .zero nat.term (.result (.atTerm (.app .one succ.term (.var 0))))⟩,
      ⟨key .fsucc, .field .zero nat.term (.child .one (.atTerm (.var 0))
        (.result (.atTerm (.app .one succ.term (.var 1)))))⟩], key .finElim, true⟩,
   -- A tip is available at every depth. A fork combines two children at n.
   ⟨key .tree, 1, element, some nat.term, 0,
     [⟨key .tip, .field .zero nat.term (.field .one (.var 1) (.result (.atTerm (.var 1))))⟩,
      ⟨key .fork, .field .zero nat.term (.child .one (.atTerm (.var 0))
        (.child .one (.atTerm (.var 1)) (.result (.atTerm (.app .one succ.term (.var 2))))))⟩],
     key .treeElim, true⟩]

def families := blocks Ref.key

set_option maxHeartbeats 5000000 in
theorem admitted : families.admit = true := by decide +kernel

/-- Use this installation for lookup, quantitative checking and computation. -/
def program : Program size := ⟨families, admitted⟩

end Linea.Library
