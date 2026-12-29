import Linea.Library

namespace Tests.Library
open Linea.Core Linea.Library
open Grade (zero one many)

private def grades : Term k → List Grade
  | .pi q _ b => q :: grades b
  | _ => []

/-- Check each lookup and the outer binders of every generated type. -/
private def inventory : List (Ref × List Grade) :=
  [(.empty, []), (.absurd, [zero, one]),
   (.unit, []), (.star, []), (.unitElim, [zero, one, one]),
   (.bit, []), (.off, []), (.on, []), (.bitElim, [zero, one, one, one]),
   (.nat, []), (.zero, []), (.succ, [one]), (.natElim, [zero, many, many, one]),
   (.pair, [zero, zero]), (.mkPair, [zero, zero, one, one]), (.pairElim, [zero, zero, zero, one, one]),
   (.sigma, [zero, zero]), (.pack, [zero, zero, one, one]), (.split, [zero, zero, zero, one, one]),
   (.id, [zero, zero, zero]), (.refl, [zero, zero]), (.j, [zero, zero, zero, one, zero, zero]),
   (.list, [zero]), (.nil, [zero]), (.cons, [zero, one, one]), (.listElim, [zero, zero, many, many, one]),
   (.vec, [zero, zero]), (.vnil, [zero]), (.vcons, [zero, zero, one, one]),
   (.vecElim, [zero, zero, many, many, zero, one]),
   (.fin, [zero]), (.fzero, [zero]), (.fsucc, [zero, one]), (.finElim, [zero, many, many, zero, one]),
   (.tree, [zero, zero]), (.tip, [zero, zero, one]), (.fork, [zero, zero, one, one]),
   (.treeElim, [zero, zero, many, many, zero, one])]

#guard inventory.map (fun (r, _) => r.key.name) == List.range size
#guard inventory.all fun (r, qs) =>
  families.resolve r.key.name == some r.key.level &&
  grades (program.signature.types r.key.level.rev) == qs &&
  match program.signature.choice r.key.level with
  | none => r.key.level != Ref.bitElim.key.level
  | some g => r.key.level == Ref.bitElim.key.level && g.erased == 1 && g.extra == 0

-- Move whole four-entry blocks, including the references in their fields.
private def exchange (a b : Ref) (r : Ref) : Key size :=
  let i := r.key.level.val
  let x := a.key.level.val
  let y := b.key.level.val
  let j := if x ≤ i && i < x+4 then y + (i-x)
           else if y ≤ i && i < y+4 then x + (i-y) else i
  { r.key with level := Fin.ofNat size j }

private def reorder (a b : Ref) : Linea.Core.Library size :=
  (blocks (exchange a b)).mergeSort (fun x y => x.key.level.val ≤ y.key.level.val)

-- Tree and Vec can trade places after Nat. Before Nat, Tree's index is out of scope.
#guard (reorder .vec .tree).admit
#guard (reorder .nat .tree).allocated
#guard !(reorder .nat .tree).admit
#guard (reorder .nat .tree).any fun d => d.key.name == Ref.tree.key.name && !d.annotations

end Tests.Library
