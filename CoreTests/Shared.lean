import Linea.Core
open Linea.Core Checker Certificate
namespace TwoModes

def key (i : Fin 8) : Key 8 := ⟨100+i.val, i⟩
def unit : Family 8 :=
  ⟨key 0,0,.nil,none,0,[⟨key 1,.result .none⟩],key 2,true,[(key 3,false)]⟩
def eqn : Family 8 :=
  ⟨key 4,2,.snoc (.snoc .nil (.univ 0)) (.var 0),some (.var 1),0,
   [⟨key 5,.result (.atTerm (.var 0))⟩],key 6,true,[(key 7,false)]⟩
def rules : Library 8 := [unit,eqn]
def sig := rules.signature
#guard rules.admit && rules.entries.length == 8
#guard rules.resolve 107 == some 7 && (rules.resolve 108).isNone
#guard (List.finRange 8).all fun i => (sig.choice i).isNone

def repeated : Library 8 := [{unit with additional := [(key 3,true)]},eqn]
#guard repeated.load && !repeated.admit
#guard !Library.allocated [{unit with additional := [(⟨102,3⟩,false)]},eqn]
#guard !Library.allocated [{unit with additional := [(⟨103,2⟩,false)]},eqn]
def forward : Library 8 := [
  ⟨key 0,1,.snoc .nil (key 4).term,none,0,[⟨key 1,.result .none⟩],key 2,true,[(key 3,false)]⟩,
  ⟨key 4,0,.nil,none,0,[⟨key 5,.result .none⟩],key 6,true,[(key 7,false)]⟩]
-- Every entry sorts in the complete table. Only the dependency order fails.
#guard (List.finRange 8).all fun i => match Literal.infer forward.types (forward.types i) with
  | some (.univ _) => true
  | _ => false
#guard forward.allocated && !forward.load
def recursive : Library 8 := [
  ⟨key 0,0,.nil,none,0,[⟨key 1,.child .one .none (.result .none)⟩],key 2,true,[(key 3,false)]⟩,eqn]
#guard recursive.load && !recursive.admit

abbrev T := Term (8+3)
def u : T := (key 0).term
def star : T := (key 1).term
def path (x : T) : T :=
  .app .zero (.app .zero (.app .zero (key 4).term u) star) x
def refl : T := .app .zero (.app .zero (key 5).term u) star
def point (idCase : Bool) : T := if idCase then refl else star
def result (idCase : Bool) (x : T) : T :=
  .app .zero (if idCase then .app .zero (.var 2) star else .var 2) x
-- The motive depends on the proof and, for equality, the endpoint.
def locals (idCase : Bool) : Locals 8 3 :=
  let p : Term (8+0) := if idCase then .pi .zero (key 0).term
    (.pi .zero (.app .zero (.app .zero (.app .zero (key 4).term (key 0).term)
      (key 1).term) (.var 0)) (.univ 0)) else .pi .zero (key 0).term (.univ 0)
  let proof : Term (8+1) := if idCase then
    .app .zero (.app .zero (key 5).term (key 0).term) (key 1).term else (key 1).term
  let b := Term.app .zero (if idCase then .app .zero (.var 0) (key 1).term else .var 0) proof
  let a : Term (8+2) := if idCase then .app .zero (.app .zero
    (.app .zero (key 4).term (key 0).term) (key 1).term) (key 1).term else (key 0).term
  .push (.push (.push .empty p) b) a

def plan {n} : Term (8+n) → Plan 8 n
  | .app _ f x => .app (plan f) (plan x)
  | .pi _ a b => .pi (plan a) (plan b)
  | .lam _ a b => .lam (plan a) (plan b)
  | _ => .atom

def outline : {n : Nat} → Locals 8 n → Outline 8 n
  | _, .empty => .empty
  | _, .push l a => .push (outline l) (plan a)

def fn (idCase live : Bool) : T :=
  let i : Fin 8 := if idCase then (if live then 6 else 7) else (if live then 2 else 3)
  let f : T := (key i).term
  let f := if idCase then Term.app .zero (.app .zero f u) star else f
  let g := Term.app .one (.app .zero f (.var 2)) (.var 1)
  if idCase then .app .zero g star else g
def checkCase (idCase live : Bool) : Bool := Id.run do
  let q : Grade := if live then .one else .zero
  let bad : Grade := if live then .zero else .one
  let c := point idCase
  let f := fn idCase live
  let t := Term.app q f c
  let z := Term.app q f (.var 0)
  let wrong := Term.app bad f c
  let many := Term.app .many f c
  let alt := fn idCase (!live)
  let l := locals idCase
  let g := l.context sig
  let allowance (k : Grade) : Budget 3 := Budget.extend k (Budget.extend .one Budget.empty)
  let check (x a : T) (k : Grade) := verdict (tryCheck rules 16 l x a (allowance k))
  let a := result idCase (.var 0)
  let other := point (!idCase)
  return (Literal.infer g f).isSome && (Literal.infer g (.app q f other)).isNone &&
    check wrong (result idCase c) .zero == .rejected && check z a q == .accepted && check z a bad == .rejected &&
    check t (result idCase c) .zero == .accepted &&
    verify rules l z a (allowance q) (outline l) (plan z) &&
    verify rules l t (result idCase c) (allowance .zero) (outline l) (plan t) &&
    !(verify rules l t (result idCase c) (allowance .zero) (outline l) .atom) &&
    verdict (tryEqual rules 16 l t (.var 1) (result idCase c)) == .accepted &&
    verdict (tryEqual rules 16 l t (.app bad alt c) (result idCase c)) == .accepted &&
    verdict (tryEqual rules 16 l z (.app bad alt (.var 0)) a) == .rejected &&
    (Replay.walk rules t (.right .iota)).isNone &&
    Dispatch.step ([eqn] ++ [unit]) t == some (.var 1) &&
    verdict (tryEqual rules 0 l t (.var 1) (result idCase c)) == .exhausted &&
    (Dispatch.step [unit] t).isSome == !idCase && (Dispatch.step [eqn] t).isSome == idCase &&
    Literal.infer g t == some (result idCase c) &&
    Literal.infer g z == some (result idCase (.var 0)) &&
    (Literal.infer g wrong).isNone && (Literal.infer g many).isNone &&
    (Dispatch.step rules many).isNone &&
    Usage.check sig z (allowance q) && !(Usage.check sig z (allowance bad)) &&
    Usage.check sig z (allowance .many) &&
    Dispatch.step rules t == some (.var 1) &&
    Replay.walk rules t .iota == some (.var 1) &&
    (Dispatch.step rules wrong).isNone && (Dispatch.step rules z).isNone &&
    (Dispatch.step rules f).isNone &&
    (Dispatch.step rules (.app q f other)).isNone
def cases := [checkCase false true, checkCase false false, checkCase true true, checkCase true false]
#guard cases.all id
end TwoModes
