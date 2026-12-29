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

-- Tree and Vec can trade places after Nat.
#guard (reorder .vec .tree).admit
-- Move just one indexed block ahead of Nat. All other annotations stay in scope.
private def forwardReference (r : Ref) : Bool :=
  let move := fun (s : Ref) =>
    let i := s.key.level.val
    let first := Ref.nat.key.level.val
    let start := r.key.level.val
    let j := if start ≤ i && i < start+4 then first + (i-start)
             else if first ≤ i && i < start then i+4 else i
    { s.key with level := Fin.ofNat size j }
  let ds : Linea.Core.Library size :=
    (blocks move).mergeSort (fun x y => x.key.level.val ≤ y.key.level.val)
  ds.allocated && !ds.admit &&
    (ds.filter (fun d => !d.annotations)).map (fun d => d.key.name) == [r.key.name]

#guard [Ref.vec, Ref.fin, Ref.tree].all forwardReference

end Tests.Library
