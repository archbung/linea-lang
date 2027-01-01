import Linea.Core
open Linea.Core Checker Certificate
namespace TwoModes

def key (i : Fin 8) : Key 8 := ⟨100+i.val, i⟩
def unit : Family 8 :=
  ⟨key 0,0,.nil,none,0,[⟨key 1,.result .none⟩],key 2,.one,[(key 3,.zero)]⟩
def eqn : Family 8 :=
  ⟨key 4,2,.snoc (.snoc .nil (.univ 0)) (.var 0),some (.var 1),0,
   [⟨key 5,.result (.atTerm (.var 0))⟩],key 6,.one,[(key 7,.zero)]⟩
def rules : Library 8 := Library.ofFamilies [unit,eqn]
#guard rules.admit && rules.entries.length == 8
#guard rules.resolve 107 == some 7 && (rules.resolve 108).isNone
#guard (List.finRange 8).all fun i => (rules.signature.choice i).isNone

def repeated : Library 8 := Library.ofFamilies [{unit with additional := [(key 3,.one)]},eqn]
#guard repeated.load && !repeated.admit
#guard !Library.allocated (Library.ofFamilies [{unit with additional := [(⟨102,3⟩,.zero)]},eqn])
#guard !Library.allocated (Library.ofFamilies [{unit with additional := [(⟨103,2⟩,.zero)]},eqn])
def forward : Library 8 := Library.ofFamilies [
  ⟨key 0,1,.snoc .nil (key 4).term,none,0,[⟨key 1,.result .none⟩],key 2,.one,[(key 3,.zero)]⟩,
  ⟨key 4,0,.nil,none,0,[⟨key 5,.result .none⟩],key 6,.one,[(key 7,.zero)]⟩]
-- Every entry sorts in the complete table. Only the dependency order fails.
#guard (List.finRange 8).all fun i => match Literal.infer forward.types (forward.types i) with
  | some (.univ _) => true
  | _ => false
#guard forward.allocated && !forward.load
def recursive : Library 8 := Library.ofFamilies [
  ⟨key 0,0,.nil,none,0,[⟨key 1,.child .one .none (.result .none)⟩],key 2,.one,[(key 3,.zero)]⟩,eqn]
#guard recursive.load && !recursive.admit

end TwoModes

namespace ThreeModes
open Linea.Core Checker Certificate

def key (i : Fin 10) : Key 10 := ⟨100+i.val, i⟩
def unit : Family 10 :=
  ⟨key 0,0,.nil,none,0,[⟨key 1,.result .none⟩],key 2,.one,[(key 3,.many),(key 4,.zero)]⟩
def eqn : Family 10 :=
  ⟨key 5,2,.snoc (.snoc .nil (.univ 0)) (.var 0),some (.var 1),0,
   [⟨key 6,.result (.atTerm (.var 0))⟩],key 7,.one,[(key 8,.many),(key 9,.zero)]⟩
def rules : Library 10 := Library.ofFamilies [unit,eqn]
def sig := rules.signature
#guard rules.admit && rules.entries.length == 10
#guard rules.resolve 109 == some 9 && (rules.resolve 110).isNone
#guard (List.finRange 10).all fun i => (sig.choice i).isNone

abbrev T := Term (10+3)
def u : T := (key 0).term
def star : T := (key 1).term
def path (x : T) : T :=
  .app .zero (.app .zero (.app .zero (key 5).term u) star) x
def refl : T := .app .zero (.app .zero (key 6).term u) star
def point (idCase : Bool) : T := if idCase then refl else star
def result (idCase : Bool) (x : T) : T :=
  .app .zero (if idCase then .app .zero (.var 2) star else .var 2) x
-- The motive depends on the proof and, for equality, the endpoint.
def locals (idCase : Bool) : Locals 10 3 :=
  let p : Term (10+0) := if idCase then .pi .zero (key 0).term
    (.pi .zero (.app .zero (.app .zero (.app .zero (key 5).term (key 0).term)
      (key 1).term) (.var 0)) (.univ 0)) else .pi .zero (key 0).term (.univ 0)
  let proof : Term (10+1) := if idCase then
    .app .zero (.app .zero (key 6).term (key 0).term) (key 1).term else (key 1).term
  let b := Term.app .zero (if idCase then .app .zero (.var 0) (key 1).term else .var 0) proof
  let a : Term (10+2) := if idCase then .app .zero (.app .zero
    (.app .zero (key 5).term (key 0).term) (key 1).term) (key 1).term else (key 0).term
  .push (.push (.push .empty p) b) a

def plan {n} : Term (10+n) → Plan 10 n
  | .app _ f x => .app (plan f) (plan x)
  | .pi _ a b => .pi (plan a) (plan b)
  | .lam _ a b => .lam (plan a) (plan b)
  | _ => .atom

def outline : {n : Nat} → Locals 10 n → Outline 10 n
  | _, .empty => .empty
  | _, .push l a => .push (outline l) (plan a)

def fn (idCase : Bool) (q : Grade) : T :=
  let i : Fin 10 := match q with
    | .one => if idCase then 7 else 2
    | .many => if idCase then 8 else 3
    | .zero => if idCase then 9 else 4
  let f : T := (key i).term
  let f := if idCase then Term.app .zero (.app .zero f u) star else f
  let g := Term.app .one (.app .zero f (.var 2)) (.var 1)
  if idCase then .app .zero g star else g
def checkCase (idCase : Bool) (q bad : Grade) : Bool := Id.run do
  let c := point idCase
  let f := fn idCase q
  let t := Term.app q f c
  let z := Term.app q f (.var 0)
  let wrong := Term.app bad f c
  let alt := fn idCase bad
  let l := locals idCase
  let g := l.context sig
  let allowance (k : Grade) : Budget 3 := Budget.extend k (Budget.extend .one Budget.empty)
  let check (x a : T) (k : Grade) := verdict (tryCheck rules 16 l x a (allowance k))
  let a := result idCase (.var 0)
  let other := point (!idCase)
  return (Literal.infer g f).isSome && (Literal.infer g (.app q f other)).isNone &&
    check wrong (result idCase c) .zero == .rejected && check z a q == .accepted && check z a bad == (if bad == .many then .accepted else .rejected) &&
    check t (result idCase c) .zero == .accepted &&
    verify rules l z a (allowance q) (outline l) (plan z) &&
    verify rules l t (result idCase c) (allowance .zero) (outline l) (plan t) &&
    !(verify rules l t (result idCase c) (allowance .zero) (outline l) .atom) &&
    verdict (tryEqual rules 16 l t (.var 1) (result idCase c)) == .accepted &&
    verdict (tryEqual rules 16 l t (.app bad alt c) (result idCase c)) == .accepted &&
    verdict (tryEqual rules 16 l z (.app bad alt (.var 0)) a) == .rejected &&
    (Replay.walk rules.program t (.right .iota)).isNone &&
    Dispatch.step ([eqn] ++ [unit]) t == some (.var 1) &&
    verdict (tryEqual rules 0 l t (.var 1) (result idCase c)) == .exhausted &&
    (Dispatch.step [unit] t).isSome == !idCase && (Dispatch.step [eqn] t).isSome == idCase &&
    Literal.infer g t == some (result idCase c) &&
    Literal.infer g z == some (result idCase (.var 0)) &&
    (Literal.infer g wrong).isNone &&
    Usage.check sig z (allowance q) && (Usage.check sig z (allowance bad) == (bad == .many)) &&
    Usage.check sig z (allowance .many) &&
    Mixed.step rules.program t == some (.var 1) &&
    Replay.walk rules.program t .iota == some (.var 1) &&
    (Mixed.step rules.program wrong).isNone && (Mixed.step rules.program z).isNone &&
    (Mixed.step rules.program f).isNone &&
    (Mixed.step rules.program (.app q f other)).isNone
def grades := [Grade.zero,.one,.many]
#guard [true,false].all fun b => grades.all fun q =>
  grades.all fun q' => q == q' || checkCase b q q'
end ThreeModes
