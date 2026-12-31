import Linea.Core.Resolve
import Linea.Core.SpecializeReduction
import CoreTests.MotiveLevels

/-! Coincident requests, distinct declarations, unused equations and
a type-preserving change of binder. -/
namespace Linea.Core.SchemeTests
open Scheme

def u : Level 2 := .var 0
def v : Level 2 := .var 1
def labels : Labels 2
  | 0 => .zero
  | 1 => u
  | 2 => v
  | _ => .succ u

def requests : List (Request 2) := [⟨0,[u,v]⟩, ⟨1,[u,v]⟩, ⟨0,[v,u]⟩]
def route (ρ : Val 2) (a b : Level 2) (origin := 0) :=
  Choice.run ρ (Choice.resolve ⟨origin,[a,b]⟩ requests)
#guard route (fun _ => 4) v u == 0
#guard route (fun _ => 4) v u 1 == 1
#guard route Fin.val v u == 2
#guard route Fin.val u u == 3

def identity (j : Nat) : Definition 0 :=
  ⟨.lam .one (.univ 1) (.var 0), .pi .one (.univ 1) (.univ j)⟩
def free (defs : List (Definition 0)) : Layout 2 := ⟨0,labels,[],defs⟩

#guard (free [identity 1]).check [] 0
-- Even an unused second definition has to validate away from the diagonal.
#guard !(free [identity 1,identity 2]).check [] 4
def aliasType : Term 1 := .app .one (.lam .one (.univ 3) (.var 0)) (.univ 1)
def converted : Definition 0 := {identity 1 with type := .pi .one (.univ 1) aliasType}
#guard !(free [converted]).check [] 0
#guard (free [converted]).check [] 1

def choose (q : Grade) (i : Fin 2) : Definition 0 :=
  ⟨.lam q (.univ 1) (.lam q (.univ 1) (.var i)), .pi q (.univ 1) (.pi q (.univ 1) (.univ 1))⟩
#guard !(free [choose .one 0]).check [] 2
#guard (free [choose .many 0, choose .many 1]).check [] 2
def observe (i : Fin 2) : Bool :=
  let t := (choose .many i).term.levels (assign labels (fun _ => 1))
  let a : Term 0 := .univ 0
  let b : Term 0 := .pi .one (.univ 0) (.univ 0)
  Expr.eq ((Expr.read labels (.app .many (.app .many t a) b)).reduce 2) (.univ .zero)
#guard observe 1 && !observe 0

-- A single data owner and two linear eliminators when u and v differ.
def unit3 : Family 3 :=
  ⟨⟨0,0⟩,0,.nil,none,1,[⟨⟨1,1⟩,.result .none⟩],⟨2,2⟩,.one,[]⟩
def unit4 : Family 4 :=
  ⟨⟨0,0⟩,0,.nil,none,1,[⟨⟨1,1⟩,.result .none⟩],⟨2,2⟩,.one,[(⟨3,3⟩,⟨.one,some 2⟩)]⟩
def shared : Plan 2 := .leaf ⟨3,labels,[unit3],[⟨.var 1,.var 2⟩]⟩
def separate : Plan 2 := .leaf ⟨4,labels,[unit4],[⟨.var 2,.var 3⟩]⟩
def split : Plan 2 := .branch u v shared separate

#guard !separate.check 2 []
#guard split.check 2 []
#guard (split.emit Fin.val).size == 4 && (split.emit (fun _ => 13)).size == 3
#guard (split.emit Fin.val).ds.admit && (split.emit (fun _ => 13)).ds.admit
#guard (Layout.mk 10 (fun i => if i == 0 then .zero else .succ u) MotiveLevels.env.library []).check [] 2

end Linea.Core.SchemeTests
