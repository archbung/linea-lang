import Linea.Surface.Universes

/-! Exercise specialization through real source files. Check the bindings
the frontend supplies, including generated operations absent from source. -/
namespace Linea.CodataLevelTests
open Surface Surface.Universes
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

private def rejects (src : String) (category : Category) (site : Span) (message : String) :=
  match Universes.load src.toUTF8 with
  | .error (.invalid d) => decide (d = Diagnostic.mk category site message none)
  | _ => false

-- The receiver has a phantom level. Its tuple must survive independently
-- of the two seed levels, including when just one pair coincides.
private def loop := "codata Loop {u : Level} : Type where
  tail : %1 Loop {u} -> Loop {u}
"

private def combine := loop ++ "combine {u v a b : Level} : (%0 S : Type a) -> (%0 T : Type b) ->
  %1 (%1 Loop {u} -> %1 Loop {v} -> Loop {u}) -> %1 S -> %1 T -> Loop {u}
combine S T f x y = f (Loop.intro {u} {a} S (\\s -> s) x) (Loop.intro {v} {b} T (\\t -> t) y)"

private def slots (scheme : Uniform) (u v a b : Nat) : Bool := Id.run do
  let ρ := fun i : Fin scheme.arity => [u,v,a,b][i.val]?.getD 0
  let calls := (scheme.plan.run ρ).bindings.filterMap fun r => do
    let (owner,.intro seed) := r.key ρ | none
    return ((owner.levels,seed),r.slot.val)
  let keys := calls.map Prod.fst
  let distinct := (calls.map Prod.snd).eraseDups
  return keys.length == 2 && keys.contains ([u],a) && keys.contains ([v],b) &&
    distinct.length == (if u == v && a == b then 1 else 2)

#guard match Universes.load combine.toUTF8 with
  | .error _ => false
  | .ok file => file.schemes.any fun s =>
    s.name == "combine" && slots s 3 4 5 6 && slots s 3 4 5 5 &&
    slots s 3 3 5 6 && slots s 3 3 5 5

-- An otherwise identical declaration still needs its own receiver.
private def second (name : String) := loop ++ "codata Other {u : Level} : Type where
  tail : %1 " ++ name ++ " {u} -> Other {u}"
#guard rejects (second "Loop") .declaration ⟨4,13,4⟩
  "expected this receiver at its declared parameters and current index"
#guard (Universes.load (second "Other").toUTF8).isOk
#guard rejects (loop ++ "codata Other {u : Level} : Type where
  tail : %1 Other {u} -> Other {suc u}") .scope ⟨4,26,5⟩
  "expected an earlier declaration or this family at its declared levels"

private def make (seed : String) := loop ++
  "make {u : Level} : (%0 S : Type u) -> %1 S -> Loop {u}
make S x = Loop.intro {u} " ++ seed ++ " S (\\s -> s) x"
#guard rejects (make "") .grammar ⟨4,12,4⟩ "missing explicit level argument"
#guard rejects (make "{0}") .typing ⟨3,1,4⟩
  "cannot establish the type of 'make' for all levels with symbolic conversion"
#guard (Universes.load (make "{u}").toUTF8).isOk

-- Neither the receiver nor any use mentions a seed level. Replacing
-- the carrier must still leave the ordinary parameter in Type 0.
private def cell (level : String) := "data Bit : Type where
  On : Bit
data Cell {v : Level} (%0 A : Type " ++ level ++ ") (%0 X : Type v) : Type v where
  Mk : %1 A -> %1 X -> Cell {v} A X
codata Source : Type where
  pull : %1 Source -> Cell {0} Bit Source"
#guard rejects (cell "v") .declaration ⟨5,8,6⟩
  "cannot establish universe bounds and formation for every instance of 'Source'"
#guard (Universes.load (cell "0").toUTF8).isOk

-- The branch equating the seed with zero must preserve the closed sort
-- of an earlier field. Its successor is still the constant one.
#guard (Universes.load ("data State : Type 1 where
  Hold : %0 Type -> State
" ++ cell "0").toUTF8).isOk

private def indexed := "data I : Type where
  Start : I
data Answer : Type where
  End : Answer
data Ask : Type where
  Close : Ask
  Next : Ask
data DoneTag : Type where
  Stopped : DoneTag
data Response {v : Level} (%0 advance : %0 I -> %0 Answer -> I) (%0 i : I) (%0 X : %0 I -> Type v) : %0 Ask -> Type v where
  Closed : %1 DoneTag -> Response {v} advance i X Close
  Read : %1 ((%1 a : Answer) -> X (advance i a)) -> Response {v} advance i X Next
codata R (%0 advance : %0 I -> %0 Answer -> I) : %0 I -> Type where
  ask : (%0 i : I) -> %1 R advance i -> (%1 m : Ask) ->
    Response {0} advance i (R advance) m"

-- The declaration alone must generate the source at an arbitrary level
-- and the linear elimination back to the small destination.
#guard match Universes.load indexed.toUTF8 with
  | .error _ => false
  | .ok file => file.schemes.any fun s =>
    let keys := (s.plan.run (fun _ => 7)).bindings.map (fun b => b.key (fun _ => 7))
    s.name == "R" && s.arity == 1 &&
      (keys.any fun k => match k with
        | (⟨4,[7]⟩,.elim .one 0) => true
        | _ => false) &&
      (keys.any fun k => match k with
        | (⟨5,[]⟩,.intro 7) => true
        | _ => false)

#guard (Universes.load (indexed ++ "
start : (%0 advance : %0 I -> %0 Answer -> I) -> (%0 S : %0 I -> Type 1) ->
  %w ((%0 i : I) -> %1 S i -> (%1 m : Ask) -> Response {1} advance i S m) ->
  (%0 i : I) -> %1 S i -> (%1 m : Ask) -> Response {0} advance i (R advance) m
start advance S step i x m = R.ask advance i (R.intro {1} advance S step i x) m").toUTF8).isOk

private def current (domain : String) := "data I : Type where
  Start : I
codata Counter : %0 I -> Type where
  tail : " ++ domain ++ " -> Counter Start"
#guard rejects (current "%1 Counter Start") .declaration ⟨4,10,2⟩
  "expected an erased index before the receiver"
#guard rejects (current "(%0 i : I) -> %1 Counter Start") .declaration ⟨4,27,7⟩
  "expected this receiver at its declared parameters and current index"
#guard (Universes.load (current "(%0 i : I) -> %1 Counter i").toUTF8).isOk

end Linea.CodataLevelTests
