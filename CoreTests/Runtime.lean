import CoreTests.Transport
import CoreTests.Reads

/-! Which closing environments and stopping points justify exact reads?
Use the same generated table and instrumented evaluator for each test. -/
namespace Tests.RuntimeChecks
open Linea.Core Runtime Checker Reads

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

local infixl:70 " •₀ " => Term.app Grade.zero
local infixl:70 " •₁ " => Term.app Grade.one

-- Each slot is replaced by a variable at exactly its substituted type.
private theorem typedImages {n m} {l : Locals 12 n} {r : Locals 12 m}
    {σ : Subst (12+n) (12+m)}
    (h : ∀ i, ∃ j, σ i = .var j ∧
      ((l.context ds.signature i).subst σ) = r.context ds.signature j) :
    Mixed.Images ds (l.context ds.signature) (r.context ds.signature) σ := by
  intro i
  obtain ⟨j,e,hj⟩ := h i
  rw [e,hj]
  exact .var

-- Local f has exactly the type of the Bit eliminator. While f is a
-- variable the scanner charges x for the first method unconditionally.
def functionCtx : Locals 12 2 := .push (.push .empty (g 0)) bits.eliminatorType.weaken

def select : T 2 := (.var 0 •₀ (.lam .zero (g 0) (g (n := 3) 0))) •₁ x •₁ g 1 •₁ g 2

def functionStore : Store 12 2 := fun i => if i.val == 0 then 3 else 2

/-- A typed image can reveal a shared group. Even checking the whole
closed term misses the unspent x because it has become a constant. -/
theorem unpaidImage :
    Judgment ds functionCtx select (g 0) both ∧
    Mixed.Images ds (functionCtx.context ds.signature) ds.signature.types (close functionStore) ∧
    Judgment ds .empty (select.subst (close functionStore)) (g 0) Budget.empty ∧
    ¬ Usage.Demand ds.signature (n := 0) (close functionStore (Slot.loc 0)) Budget.empty ∧
    observe ds .strict functionStore select 3 = some (g 1,[0]) ∧
    observe ds .name functionStore select 3 = some (g 1,[0]) ∧
    honors both [0] = false := by
  refine ⟨accepted (r := tryCheck ds 64 functionCtx select (g 0) both) (by decide +kernel),
    ?_,accepted (r := tryCheck ds 64 .empty (select.subst (close functionStore)) (g 0)
      Budget.empty) (by decide +kernel),?_,by decide +kernel⟩
  · exact typedImages (l := functionCtx) (r := .empty) (by decide +kernel)
  · rw [← Usage.check_iff]
    decide +kernel

-- The same store works if the selector argument is erased.
def discard : T 2 := (.lam .zero bits.eliminatorType.weaken.weaken (.var 2)) •₀ .var 0

theorem erasedImage :
    Judgment ds functionCtx discard (g 0) (Budget.single 1) ∧
    Judgment ds .empty (discard.subst (close functionStore)) (g 0) Budget.empty ∧
    (∀ i : Fin 2, Budget.single 1 i ≠ .zero →
      Usage.check ds.signature (n := 0) (close functionStore (Slot.loc i)) Budget.empty = true) ∧
    observe ds .strict functionStore discard 3 = some (g 2,[1]) ∧
    observe ds .name functionStore discard 3 = some (g 2,[1]) ∧
    honors (n := 2) (Budget.single 1) [1] = true := by
  exact ⟨accepted (r := tryCheck ds 64 functionCtx discard (g 0) (Budget.single 1))
    (by decide +kernel),accepted (r := tryCheck ds 64 .empty (discard.subst (close functionStore))
      (g 0) Budget.empty) (by decide +kernel),by decide +kernel⟩

def duplicate : Subst (12+2) (12+2) := Subst.ofLocals (n := 2) (m := 2) (Nat.le_refl 12)
  (fun _ => x)

/-- Equal bits in separate slots still incur two different lookups.
Identifying the roles by substitution instead charges the same slot twice. -/
theorem aliasedChoice (v : Bool) :
    Mixed.Images ds (ctx.context ds.signature) (ctx.context ds.signature) duplicate ∧
    direct.subst duplicate = alias ∧
    Sample direct both v v v [0,1] [0,1] ∧
    Sample alias reusable v v v [1,1] [1,1] ∧
    ¬ Judgment ds ctx alias (g 0) (Budget.single 1) := by
  exact ⟨typedImages (l := ctx) (r := ctx) (by decide +kernel),by decide +kernel,
    (choice v v).2.1,(controls v v).2.2.2.1,rejected (controls v v).2.2.2.2.1⟩

private def next (s : Strategy) (p v : Bool) (t : T 2) :=
  (tick ds s (store p v) (erase t)).map fun r => (r.event, r.next)

/-- Passing the completed selector leaves one shared obligation. The beta
step spends nothing. Reading the tag leaves just the payload to fetch. -/
theorem passedSelector (p v : Bool) :
    Judgment ds ctx (arms x x) arrow (Budget.single 1) ∧
    measure .strict (arms x x) p v = some (erase (arms x x),[]) ∧
    measure .name (arms x x) p v = some (erase (arms x x),[]) ∧
    honors (n := 2) (Budget.single 1) [] = false ∧
    Sample passed both p v v [0,1] [0,1] ∧
    next .strict p v passed = some (.beta,erase direct) ∧
    next .strict p v direct = some (.read 0,erase (arms x x •₁ g (pos p))) ∧
    Usage.check ds.signature (erase (arms x x •₁ g (pos p))) (Budget.single 1) = true ∧
    Usage.check ds.signature (erase (arms x x •₁ g (pos p))) both = false ∧
    next .strict p v (arms x x •₁ g (pos p)) = some (.rule,x) ∧
    next .strict p v x = some (.read 1,g (pos v)) ∧
    Usage.check ds.signature (g (pos v)) (n := 2) Budget.empty = true := by
  refine ⟨accepted (r := tryCheck ds 64 ctx (arms x x) arrow (Budget.single 1))
    (by decide +kernel),?_,?_,by decide +kernel,(choice p v).2.2.1,?_⟩
  all_goals cases p <;> cases v <;> decide +kernel

/-- Forcing one alternative prematurely breaks payment immediately.
The other alternative still demands x after its allowance was spent. -/
theorem eagerSpending (p v : Bool) :
    next .eagerArms p v direct = some (.read 1,erase (arms (g (pos v)) x •₁ b)) ∧
    Usage.check ds.signature (erase (arms (g (pos v)) x •₁ b)) (Budget.single 0) = false ∧
    events .eagerArms direct p v = some [.read 1,.read 1,.read 0,.rule] := by
  cases p <;> cases v <;> decide +kernel

-- Put a nullary Nat in slot 0 and the seed in slot 1.
def mixed : Locals 12 2 := .push (.push .empty (g 0)) (g 4)
def inputs (v : Bool) : Store 12 2 := fun i => if i.val == 0 then 5 else pos v
def successor : T 2 := g 6 •₁ .var 0

/-- Readback of the by-name stop already looks like one. The machine
has not fetched the predecessor. Its residual demand is still linear. -/
theorem successorStop (v : Bool) :
    Judgment ds mixed successor (g 4) (Budget.single 0) ∧
    Mixed.Images ds (mixed.context ds.signature) ds.signature.types (close (inputs v)) ∧
    (∀ i : Fin 2, Usage.check ds.signature (close (inputs v) (Slot.loc i))
      (n := 0) Budget.empty = true) ∧
    observe ds .name (inputs v) successor 1 = some (successor,[]) ∧
    project (inputs v) successor = g 6 •₁ g 5 ∧
    honors (n := 2) (Budget.single 0) [] = false ∧
    Usage.check ds.signature successor Budget.empty = false ∧
    observe ds .strict (inputs v) successor 1 = none ∧
    observe ds .strict (inputs v) successor 2 = some (g 6 •₁ g 5,[0]) := by
  refine ⟨accepted (r := tryCheck ds 64 mixed successor (g 4) (Budget.single 0))
    (by decide +kernel),typedImages (l := mixed) (r := .empty) ?_,?_⟩
  all_goals cases v <;> decide +kernel

/-- Recursing on the same successor forces the deferred lookup. The
first slot determines the number of flips, the second supplies the seed. -/
theorem forcedSeed (v : Bool) :
    Judgment ds mixed (seed successor) (g 0) both ∧
    Judgment ds .empty ((seed successor).subst (close (inputs v))) (g 0) Budget.empty ∧
    (search ds (n := 0) ((seed successor).subst (close (inputs v))) 64).map Subtype.val =
      some (g (pos (!v))) ∧
    observe ds .strict (inputs v) (seed successor) 64 = some (g (pos (!v)),[0,1]) ∧
    observe ds .name (inputs v) (seed successor) 64 = some (g (pos (!v)),[0,1]) ∧
    honors both [0,1] = true ∧
    Sample (seed (g 6 •₁ (g 6 •₁ g 5))) (Budget.single 1) v v v [1] [1] := by
  refine ⟨accepted (r := tryCheck ds 64 mixed (seed successor) (g 0) both) (by decide +kernel),
    accepted (r := tryCheck ds 64 .empty ((seed successor).subst (close (inputs v)))
      (g 0) Budget.empty) ?_,?_⟩
  all_goals cases v <;> decide +kernel

end Tests.RuntimeChecks

namespace Tests.Transport
open Linea.Core Runtime Checker

-- The proof argument is a live beta redex inside an erased operand.
def delayedRefl : T 0 := .app .one (.lam .one (path (g 1)) (.var 0)) reflTerm
def delayedTransport := (body (.var 0)).instantiate delayedRefl

/-- At the source, transport first needs a constructor. Both machines
can dispatch immediately and spend no lookup on the proof. -/
theorem delayed :
    Judgment ds .empty delayedTransport (g 0) Budget.empty ∧
    Mixed.step ds.program (n := 0) delayedTransport = none ∧
    Mixed.Steps ds.program (n := 0) delayedTransport (g 1) ∧
    Mixed.Runtime.root ds (n := 0) (erase delayedTransport) = some (g 1) ∧
    (Runtime.run ds .strict (n := 0) Fin.elim0 (erase delayedTransport) 2).map Mixed.Runtime.Trace.events =
      some [.rule] ∧
    (Runtime.run ds .name (n := 0) Fin.elim0 (erase delayedTransport) 2).map Mixed.Runtime.Trace.events =
      some [.rule] := by
  refine ⟨accepted (r := tryCheck ds 64 .empty delayedTransport (g 0) Budget.empty)
    (by decide +kernel),by decide +kernel,?_,by decide +kernel⟩
  exact .snoc (.snoc .nil (.appR .beta)) (.root (by decide +kernel))

end Tests.Transport
