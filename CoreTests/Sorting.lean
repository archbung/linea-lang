import CoreTests.Sorting.Budgets

/-! Generate ordinary Linea clients for literal key lists. Check the
open program, its output and the three witnesses at their own budgets.
Checking is bounded. An exhausted search never counts as a rejection. -/
namespace Tests.Sorting
open Linea.Core Checker Tests.Prelude Linea.Surface
local instance : BEq String := ⟨fun a b => decide (a = b)⟩

-- Render proof terms as ordinary Linea. Each payload has type A.
def numeral : Nat → String
  | 0 => "Zero"
  | n+1 => "(Succ " ++ numeral n ++ ")"

def name (x : Row) := "p" ++ toString x.2
def entry (x : Row) :=
  "(Pack Bit (\\_ -> A) " ++ (if x.1 then "On " else "Off ") ++ name x ++ ")"

def vector : Rows → String
  | [] => "(Vec.Nil (Row A))"
  | x::xs => s!"(Vec.Cons (Row A) {numeral xs.length} {entry x} {vector xs})"

def emit : {l r : Rows} → Route l r → String
  | _, _, .nil => "nil"
  | _, _, @Route.keep l r x p =>
      s!"(keep {numeral l.length} {entry x} {vector l} {vector r} {emit p})"
  -- The swap rule names the two rows in output order.
  | _, _, .swap x y t => s!"(swap {numeral t.length} {entry y} {entry x} {vector t})"
  | l, r, @Route.trans _ m _ p q =>
      s!"(trans {numeral l.length} {vector l} {vector m} {vector r} {emit p} {emit q})"

-- A relation closed under nil, cons, adjacent exchange and composition.
def rules := "
  (%0 R : (%0 n : Nat) -> %0 Vec (Row A) n -> %0 Vec (Row A) n -> Type) ->
  %w R Zero (Vec.Nil (Row A)) (Vec.Nil (Row A)) ->
  %w ((%0 n : Nat) -> (%0 a : Row A) -> (%0 u : Vec (Row A) n) -> (%0 v : Vec (Row A) n) ->
      %1 R n u v -> R (Succ n) (Vec.Cons (Row A) n a u) (Vec.Cons (Row A) n a v)) ->
  %w ((%0 n : Nat) -> (%0 b : Row A) -> (%0 a : Row A) -> (%0 u : Vec (Row A) n) ->
      R (Succ (Succ n)) (Vec.Cons (Row A) (Succ n) a (Vec.Cons (Row A) n b u))
                        (Vec.Cons (Row A) (Succ n) b (Vec.Cons (Row A) n a u))) ->
  %w ((%0 n : Nat) -> (%0 u : Vec (Row A) n) -> (%0 v : Vec (Row A) n) ->
      (%0 w : Vec (Row A) n) -> %1 R n u v -> %1 R n v w -> R n u w) ->
"

def client (keys : List Bool) : String :=
  let xs := keys.zipIdx
  let n := numeral xs.length
  let args := String.join (xs.map fun x => " " ++ name x)
  let erased := String.join (xs.map fun x => s!"(%0 {name x} : A) -> ")
  let live := String.join (xs.map fun _ => "%1 A -> ")
  let vec := s!"Vec (Row A) {n}"
  let before := vector xs
  let after := vector (ordered xs)
  let call := s!"(run A{args})"
  let report := s!"(Pack Bit (\\_ -> {vec}) On {call})"
  let bins := s!"(bins A {n} {before})"
  s!"run : (%0 A : Type) -> {live}{vec}
run A{args} = sortBits A {n} {before}

output : (%0 A : Type) -> {erased}Id ({vec}) {call} {after}
output A{args} = Refl ({vec}) {after}

ordered : (%0 A : Type) -> {erased}Id (Report A {n}) (scan A {n} {call} Off) {report}
ordered A{args} = Refl (Report A {n}) {report}

stable : (%0 A : Type) -> {erased}Id (Bins A) (bins A {n} {call}) {bins}
stable A{args} = Refl (Bins A) {bins}

permuted : (%0 A : Type) -> {erased}{rules}  R {n} {before} {call}
permuted A{args} R nil keep swap trans = {emit (route xs)}
"


def source := include_str "../examples/sort.linea"

def library : Except Error Source := do
  let s ← load Linea.Library.source 512
  let defs ← s.checkBytes source.toUTF8
  return {s with definitions := s.definitions ++ defs}

def extra (text : String) : Except Error Source := do
  let s ← library
  let defs ← s.checkBytes text.toUTF8
  return {s with definitions := s.definitions ++ defs}

#guard (show Option Bool from do
  let c ← code (← library.toOption)
  return c.inert families && c.laws families) == some true

def locals : (n : Nat) → Locals 51 (n+1)
  | 0 => .push .empty (.univ 0)
  | n+1 => .push (locals n) (.var (Slot.loc (Fin.last n)))

private def strip {m : Nat} (n : Nat) : List Grade → T m → T m → Option (T n × T n)
  | [], t, a => if h : m = n then some (h ▸ t, h ▸ a) else none
  | q::qs, .lam w _ t, .pi z _ a =>
    if w == q && z == q then strip (m := m+1) n qs t a else none
  | _, _, _ => none

def opened (s : Source) (n : Nat) (name : String) (q : Grade) :
    Option (T (n+1) × T (n+1)) := do
  let e ← s.definitions.lookup name
  if h : s.size = 51 then
    let t : Term 51 := h ▸ e.term
    let a : Term 51 := h ▸ e.type
    strip (m := 0) (n+1) (.zero :: List.replicate n q) t a
  else none

def checks (keys : List Bool) : Bool := Id.run do
  let .ok s := extra (client keys) | return false
  let n := keys.length
  let some c := code s | return false
  let some (t,a) := opened s n "run" .one | return false
  let trial := fun x y u => verdict (tryCheck families s.env.fuel (locals n) x y u)
  let ty : T (n+1) := Term.var (Slot.loc (Fin.last n))
  let slot : Nat → T (n+1) := fun j => Term.var (Slot.loc (⟨n-1-j, by omega⟩ : Fin (n+1)))
  let call := c.run ty (c.num n) (c.encode ty slot keys.zipIdx)
  return verdict (tryEqual families s.env.fuel (locals n) t call a) == .accepted &&
    trial t a (live n) == .accepted &&
    (n == 0 || trial t a Budget.empty == .rejected) &&
    ["ordered", "stable", "permuted", "output"].all fun k =>
      match opened s n k .zero with
      | none => false
      | some (x,y) => trial x y Budget.empty == .accepted

#guard checks []
#guard checks [true,false,false]
#guard checks [true,true]

-- Each negative has a positive variant changing only the bad branch
-- or the order of the compared payloads.
def singletonControl := "bad : Vec (Row (%1 Bit -> Bit)) (Succ Zero)
bad = sortBits (%1 Bit -> Bit) (Succ Zero)
  (singleton (Row (%1 Bit -> Bit))
    (Pack Bit (\\_ -> %1 Bit -> Bit) On (\\x -> Bit.elim (\\_ -> Bit) x Off On)))"

def tiesControl (other : String) := "-- Both vectors are ordered and use each linear function once.
Fn : Type
Fn = %1 Nat -> Nat

tied : %1 Fn -> %1 Fn -> Vec (Row Fn) (Succ (Succ Zero))
tied f g =
  Vec.Cons (Row Fn) (Succ Zero) (Pack Bit (\\_ -> Fn) On f)
    (singleton (Row Fn) (Pack Bit (\\_ -> Fn) On g))

flipped : %1 Fn -> %1 Fn -> Vec (Row Fn) (Succ (Succ Zero))
flipped f g = tied g f

_ : (%0 f : Fn) -> (%0 g : Fn) ->
    Id (Report Fn (Succ (Succ Zero))) (scan Fn (Succ (Succ Zero)) (flipped f g) Off)
      (Pack Bit (\\_ -> Vec (Row Fn) (Succ (Succ Zero))) On (flipped f g))
_ f g = Refl (Report Fn (Succ (Succ Zero)))
  (Pack Bit (\\_ -> Vec (Row Fn) (Succ (Succ Zero))) On (flipped f g))

_ : (%0 f : Fn) -> (%0 g : Fn) ->
    Id (Bins Fn) (bins Fn (Succ (Succ Zero)) (" ++ other ++ " f g))
       (bins Fn (Succ (Succ Zero)) (tied f g))
_ f g = Refl (Bins Fn) (bins Fn (Succ (Succ Zero)) (tied f g))"

#guard (extra (singletonControl.replace "x Off On" "x x On")).isOk
#guard match extra singletonControl with
  | .error (.invalid d) => decide (d.category = .usage ∧ d.site.line = 4 ∧
      d.message = "use linear binder 'x' exactly once in each alternative")
  | _ => false
#guard (extra (tiesControl "tied")).isOk
#guard match extra (tiesControl "flipped") with
  | .error (.invalid d) => decide (d.category = .typing ∧ d.site.line = 22)
  | _ => false

-- An unsorted input must clear the flag and return both payloads.
private def descending :=
  let v := vector [(true,0),(false,1)]
  let n := numeral 2
  let out := s!"(Pack Bit (\\_ -> Vec (Row A) {n}) Off {v})"
  s!"_ : (%0 A : Type) -> (%0 p0 : A) -> (%0 p1 : A) ->
    Id (Report A {n}) (scan A {n} {v} Off) {out}
_ A p0 p1 = Refl (Report A {n}) {out}"

#guard (extra descending).isOk

-- Keeping both rows proves only the identity permutation. The
-- unsorted input and the call have different endpoints here.
#guard match extra ((client [true,false]).replace
    (emit (route [(true,0),(false,1)])) (emit (identity [(true,0),(false,1)]))) with
  | .error (.invalid d) => decide (d.category = .typing)
  | _ => false

end Tests.Sorting
