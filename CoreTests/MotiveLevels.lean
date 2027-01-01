import Linea.Surface

/-! Concrete eliminator entries in both directions. The two linear heads
must share their data owner but recurse through their own selected key. -/
namespace MotiveLevels
open Linea.Core Linea.Surface

def key (j : Fin 10) : Key 10 := ⟨j.val,j⟩
def nat : Family 10 :=
  ⟨key 0,0,.nil,none,0,
    [⟨key 1,.result .none⟩, ⟨key 2,.child .one .none (.result .none)⟩],
    key 3,.one,[(key 4,⟨.one,some 1⟩)]⟩

-- An indexed chain in universe one. Each link stores its predecessor at index n.
def chain : Family 10 :=
  ⟨key 5,0,.nil,some (key 0).term,1,
    [⟨key 6,.result (.atTerm (key 1).term)⟩,
     ⟨key 7,.field .zero (key 0).term (.child .one (.atTerm (.var 0))
       (.result (.atTerm (.app .one (key 2).term (.var 1)))))⟩],
    key 8,.one,[(key 9,⟨.one,some 0⟩)]⟩

def env : Environment 10 := { library := Library.ofFamilies [nat,chain], names :=
  [("Nat",0),("Zero",1),("Succ",2),("Fold",3),("Large",4),
   ("Chain",5),("End",6),("Link",7),("Ind",8),("Count",9)] }

#guard env.library.admit
-- An explicit zero and the default coincide on Nat. Changing the grade
-- instead keeps the level but still requires a permitted scrutiny.
def change (q : Grade) (v : Nat) : Library 10 :=
  Library.ofFamilies [{nat with additional := [(key 4,⟨q,some v⟩)]},chain]
#guard (change .one 0).load && !(change .one 0).admit
#guard (change .many 0).admit
#guard (change .zero 1).load && !(change .zero 1).admit

def swapped : Family 10 :=
  { nat with primary := ⟨.one, some 1⟩, additional := [(key 4,.one)] }
#guard Library.admit (Library.ofFamilies [swapped,chain])
#guard swapped.resultLevel == 1 && swapped.universeLevel == 0

def singleton : Family 4 :=
  ⟨⟨0,0⟩,0,.nil,none,0,[⟨⟨1,1⟩,.result .none⟩],
    ⟨2,2⟩,.one,[(⟨3,3⟩,⟨.zero,some 1⟩)]⟩
#guard Library.admit (Library.ofFamilies [singleton])

def report (t a : String) : String :=
  match check env t (some a) with
  | .ok _ => "ok"
  | .error (.invalid e) => match e.category with
    | .typing => "type"
    | .usage => "usage"
    | _ => e.message
  | .error _ => "exhausted"

def upward (head : String) := head ++ " (\\_ -> Type) Nat (\\t x -> x) (Succ Zero)"
def down (head : String) (body := "Succ x") :=
  head ++ " (\\n s -> Nat) Zero (\\n t x -> " ++ body ++ ") (Succ Zero) (Link Zero End)"

#guard report (upward "Large") "Type" == "ok"
#guard report (upward "Fold") "Type" == "type"
#guard report (down "Count") "Nat" == "ok"
#guard report (down "Ind") "Nat" == "type"
#guard report (down "Count" "Zero") "Nat" == "usage"

-- The result's recursive call must carry both the predecessor index and
-- the small-result head. An accidentally retained primary head is ill-typed.
def recursiveHead : Bool := Id.run do
  let .ok src := check env (down "Count") (some "Nat") | return false
  let some dst := Mixed.step (n := 0) env.library.program src.term | return false
  unless Mixed.Runtime.root (n := 0) env.library (Runtime.erase src.term) == some (Runtime.erase dst) do
    return false
  let .app .one _ recCall := dst | return false
  let some (j,args) := Dispatch.view (d := 10) (n := 0) recCall [] | return false
  return j.val == 9 && args[3]? == some (.zero, (key 1).term (n := 0)) &&
    args[4]? == some (.one, (key 6).term (n := 0))
#guard recursiveHead

def computes (input expected a : String) : Bool := Id.run do
  let .ok src := check env input (some a) | return false
  let .ok dst := check env expected (some a) | return false
  let some result := Checker.evaluate 128 src.valid | return false
  return result.value == dst.term

#guard computes (upward "Large") "Nat" "Type"
#guard computes (down "Count") "Succ Zero" "Nat"
#guard computes (down "Count" "x") "Zero" "Nat"
end MotiveLevels
