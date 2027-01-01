import CoreTests.Mixed.IndexedAction
import CoreTests.Mixed.LayerAction
import Linea.Core.Mixed.MarkedExample
import Linea.Core.Mixed.MarkLayerBase

/-! Test the layer predicate itself on two loaded tables. The successor
probes inspect syntax. They need no candidate or typing assumptions. -/
namespace Linea.Core.Mixed.Marked.LayerTests
open Dispatch (Args head applyArgs parameters pick)
open Example (oneType)

section Normal
variable {d n : Nat} {p : Program d} {x y : Term (d+n)}

-- The constructor spines below contain only inert variable applications.
private inductive Inert (p : Program d) : Term (d+n) → Prop where
  | var : Inert p (.var i)
  | app : Inert p f → Inert p u → step p (.app q f u) = none → Inert p (.app q f u)

private theorem Inert.stop (h : Inert p x) (e : Step p x y) : False := by
  induction h generalizing y with
  | var => cases e with | root => contradiction
  | app f _ no ih jh =>
    cases e with
    | root e => rw [no] at e; contradiction
    | beta => cases f
    | appL e => exact ih e
    | appR e => exact jh e

private theorem Inert.eq (h : Inert p x) (e : Steps p x y) : x = y := by
  induction e with
  | nil => rfl
  | snoc _ e ih => cases ih; exact (h.stop e).elim

private theorem visible {ds : Library d} {k} {M : Ordinary (program ds)} {X : FamilyAt d n}
    {b : Bool} {L : Layer d k} {D : Family d} {s : Subst (d+k) (d+n)}
    {R : Term (d+n)} (a : D.Ctor) (ys : Args (d+n))
    (row : ResponseRow d D.index.isSome b D.arity)
    (ha : pick D a.key.level = some a) (_grades : ys.map Prod.fst = Dispatch.ctorGrades D a)
    (hm : mark b L.carrier D a = some row)
    (normal : Inert (program ds) (applyArgs (head a.key.level) ys))
    (fields : rowAt M X row (parameters D.arity (L.actuals s R))
      ((D.head D.key).subst (parameters D.arity ys)) (L.apply D s R) (ys.drop D.arity)) :
    layer M X b L D s R (applyArgs (head a.key.level) ys) := by
  refine ⟨.intro _ (fun _ e => (normal.stop e).elim),?_⟩
  intro c zs hit _ path r mr
  obtain ⟨key,rfl⟩ := Dispatch.head_inj (normal.eq path)
  rw [← key,ha] at hit
  cases hit
  rw [hm] at mr
  cases mr
  exact fields

end Normal

namespace Indexed
open IndexedTests

private def L : Layer 23 3 := ⟨responseId,0,2,[.var 2,.var 1],some (.var 0)⟩
private def D := response successor
private def env (j : Fin 23) : Subst (23+3) (23+10) :=
  parameters 3 [(.zero,nextIndex),(.zero,current),(.zero,(key j).term)]
private def readCtor : D.Ctor := ⟨key 17,
  .field .one (.pi .one answerKey.term (.app .zero (.var 1) successor))
    (.result (.atTerm (key 6).term))⟩
private def readRow : ResponseRow 23 true true 3 :=
  .child .one (.bind .one answerKey.term (.direct (.atTerm successor)))
    (.result (.atTerm (key 6).term))
private def args : Args (23+10) :=
  [(.zero,nextIndex),(.zero,current),(.zero,seedFamily),(.one,continuation)]

private def sameReply : FamilyAt 23 10 := fun r i x =>
  ∃ a, i = some (.app .zero (.app .zero (nextIndex.rename r) (current.rename r)) a) ∧
    x = .app .one (continuation.rename r) a

private def accepts (j : Fin 23) :=
  layer (oneType (program table)) sameReply true L D (env j) seedFamily
private def read : T := .app .one (headAt 17 seedFamily) continuation

example : load table = true ∧ resolve (catalog table) L.target = some D ∧
    (ask (.var 0)).result = .request .one askKey.term (.layer L) := ⟨by decide +kernel,rfl,rfl⟩

private theorem marked : mark true L.carrier D readCtor = some readRow := by
  unfold mark readCtor
  simp only [markFields,position]
  rw [position.eq_def]
  rfl

theorem exposed : accepts 6 read := by
  refine visible (D := D) readCtor args readRow rfl rfl marked ?_ ?_
  · exact .app (.app (.app (.app .var .var rfl) .var rfl) .var rfl) .var rfl
  · refine ⟨rfl,⟨snCandidate.loc (d := 23) (n := 10) 1,?_⟩,.refl _⟩
    intro m r _ a _
    exact ⟨a,rfl,rfl⟩

-- The continuation must accept each ordinary reply. Fixing the index
-- to the old free reply fails when the next argument is a fresh local.
private def stale : FamilyAt 23 10 := fun r i _ => i = some ((nextAt reply).rename r)

theorem staleReply :
    ¬ layer (oneType (program table)) stale true L D (env 6) seedFamily read := by
  intro h
  have row := h.2 readCtor args rfl rfl .nil readRow marked
  have c := (oneType (program table)).cand (n := 11) (A := .univ 0) rfl
  have eq : Term.app .zero (.app .zero nextIndex.weaken current.weaken) (.var 0) =
      (nextAt reply).weaken :=
    Option.some.inj (row.2.1.2 (m := 11) Fin.succ LocalRen.weaken _ (c.loc 0))
  exact (by decide +kernel : Term.app .zero (.app .zero nextIndex.weaken current.weaken) (.var 0) ≠
    (nextAt reply).weaken) eq

-- No constructor can be reached from an unknown local.
theorem neutral : accepts 6 (.var 0) := by
  refine ⟨snCandidate.loc (d := 23) (n := 10) 0,?_⟩
  intro a ys _ _ path
  have e := Inert.eq .var path
  have view := Dispatch.view_args (n := 10) a.key.level ys []
  rw [← e] at view
  contradiction

-- Keep the same Read and continuation. The other selector belongs
-- to Closed, so even a correct reply probe cannot justify the result.
theorem wrongSelector : ¬ accepts 5 read := by
  intro h
  have row := h.2 readCtor args rfl rfl .nil readRow marked
  have eq : Conv (program table)
      (.app .zero (headAt 15 seedFamily) (key 6).term)
      (.app .zero (headAt 15 seedFamily) (key 5).term) := row.2.2
  obtain ⟨y,p,q⟩ := eq.join (disjoint (by decide +kernel))
  have rigid (j : Fin 23) : Inert (program table)
      (.app .zero (headAt 15 seedFamily) (key j).term) :=
    .app (.app (.app (.app .var .var rfl) .var rfl) .var rfl) .var
      ((by decide +kernel : ∀ k : Fin 23, step (program table)
        (.app .zero (headAt 15 seedFamily) (key k).term) = none) j)
  exact (by decide +kernel : Term.app .zero (headAt 15 seedFamily) (key 6).term ≠
    .app .zero (headAt 15 seedFamily) (key 5).term) (((rigid 6).eq p).trans ((rigid 5).eq q).symm)

-- Closed returns at the other selector and carries no successor.
-- Its ordinary field suffices even when the successor test is empty.
private def closedCtor : D.Ctor :=
  ⟨key 16,.field .one doneKey.term (.result (.atTerm (key 5).term))⟩
private def closedRow : ResponseRow 23 true true 3 :=
  .field .one doneKey.term (.result (.atTerm (key 5).term))

theorem closed :
    layer (oneType (program table)) (fun _ _ _ => False) true L D (env 5) seedFamily
      (.app .one (headAt 16 seedFamily) (.var 0)) := by
  refine visible (D := D) closedCtor
    [(.zero,nextIndex),(.zero,current),(.zero,seedFamily),(.one,.var 0)] closedRow rfl rfl rfl ?_ ?_
  · exact .app (.app (.app (.app .var .var rfl) .var rfl) .var rfl) .var rfl
  · have c := (oneType (program table)).cand (n := 10) (A := .univ 0) rfl
    exact ⟨rfl,c.loc 0,.refl _⟩

end Indexed

namespace Console
open ConsoleTests

private def D := response low 0
private def bothCtor : D.Ctor :=
  ⟨low.both,.field .one bit (.field .one (.var 1) (.result .none))⟩
private def bothRow : ResponseRow 21 false false 1 :=
  .field .one bit (.child .one (.direct .none) (.result .none))
private def args (p x : T 2) : Args (21+2) := [(.zero,R),(.one,p),(.one,x)]
private def accepts := Marked.layer (oneType (program ds)) (n := 2)
  (fun r _ x => x = (Term.var 0).rename r) false ConsoleTests.layer D (parameters 0 []) R

example : load ds = true ∧ resolve (catalog ds) ConsoleTests.layer.target = some D :=
  ⟨by decide +kernel,rfl⟩

private theorem marked : mark false 0 D bothCtor = some bothRow := by
  unfold mark bothCtor
  simp only [markFields,position]
  rfl

-- Both stores two fields. Only the second must pass the successor test.
theorem simultaneous : accepts (both (.var 1) (.var 0)) := by
  refine visible (D := D) bothCtor (args (.var 1) (.var 0)) bothRow rfl rfl marked ?_ ?_
  · exact .app (.app (.app .var .var (by decide +kernel)) .var rfl) .var rfl
  · have c := (oneType (program ds)).cand (n := 2) (A := .univ 0) rfl
    exact ⟨rfl,c.loc 1,rfl,rfl,.refl _⟩

-- The failing constructor is reached by a generated observation.
theorem swapped : ¬ accepts (observe (roll (both (.var 0) (.var 1)))) := by
  intro h
  have path : Steps (program ds) (n := 2) (observe (roll (both (.var 0) (.var 1))))
      (both (.var 0) (.var 1)) := .snoc .nil (.root (by decide +kernel))
  have row := h.2 bothCtor (args (.var 0) (.var 1)) rfl rfl path bothRow marked
  have eq : (Term.var 1 : T 2) = .var 0 := row.2.2.2.1
  contradiction

-- A correct successor cannot conceal an invalid ordinary payload.
-- The one-type test would have to normalize dup applied to itself.
theorem badPayload : ¬ accepts (both Example.dup (.var 0)) := by
  intro h
  have row := h.2 bothCtor (args Example.dup (.var 0)) rfl rfl .nil bothRow marked
  exact Example.fails (ds := program ds) (n := 2) row.2.1

end Console
end Linea.Core.Mixed.Marked.LayerTests
