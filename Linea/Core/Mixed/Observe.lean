import Linea.Core.Mixed.ErasedPaths

/-! Two weak evaluators with substitution for internal binders. Only
external slots are instrumented. The store supplies nullary declaration
heads. Its interpretation as data is a premise of the client. -/
namespace Linea.Core.Mixed.Runtime
open Dispatch (view head)
open Linea.Core.Runtime (erase dummy mask again subst)

inductive Strategy where
  | strict | name | eagerArms
  deriving DecidableEq

inductive Event (n : Nat) where
  | read (i : Fin n)
  | beta | rule
  deriving DecidableEq

abbrev Store (d n : Nat) := Fin n → Fin d

variable {d n : Nat}

def close (ρ : Store d n) : Subst (d+n) (d+0) :=
  Subst.ofLocals (Nat.le_refl d) (fun i => head (ρ i))

/-- Readback is for the proof only. It does not perform or log lookups. -/
def project (ρ : Store d n) (x : Term (d+n)) := erase (x.subst (close ρ))

variable {ds : Library d} {ρ : Store d n} {x y : Term (d+n)}

theorem projectErase (ρ : Store d n) (x : Term (d+n)) :
    project ρ (erase x) = project ρ x := by
  rw [project,project,subst,subst,again]

private theorem openBody {k} (b : Term (k+1)) (x : Term k) :
    erase (b.instantiate x) = (erase b).instantiate (erase x) := by
  rw [Term.instantiate,subst,Term.instantiate]
  apply congrArg (fun s => (erase b).subst s)
  funext i
  cases i using Fin.cases <;> rfl

/-- External lookup stutters. Contractions project to actual target
steps, even when the environment closes a previously neutral term. -/
inductive Transition (ds : Library d) (ρ : Store d n) :
    Term (d+n) → Event n → Term (d+n) → Prop where
  | read (i : Fin n) : Transition ds ρ (.var (Slot.loc i)) (.read i) (head (ρ i))
  | beta {q : Grade} {b : Term (d+(n+1))} {x : Term (d+n)} :
      Transition ds ρ (.app q (.lam q dummy b) x) .beta (b.instantiate (mask q x))
  | rule {x y : Term (d+n)} : root ds x = some y → Transition ds ρ x .rule y
  | left {x y t : Term (d+n)} {q e} : Transition ds ρ x e y →
      Transition ds ρ (.app q x t) e (.app q y t)
  | right {x y t : Term (d+n)} {q e} : q ≠ .zero → Transition ds ρ x e y →
      Transition ds ρ (.app q t x) e (.app q t y)

theorem Transition.sound {e} (ok : admit ds = true) (p : Transition ds ρ x e y) :
    project ρ x = project ρ y ∨ Move ds (n := 0) (project ρ x) (project ρ y) := by
  have fixed : Fixed (close ρ) := Subst.preserves_ofLocals _ _
  induction p with
  | read i =>
    left
    simp only [project,Term.subst,head,close,Subst.ofLocals,Slot.split_loc,
      Slot.split_decl,Fin.castLE_refl]
  | @beta q b v =>
    right
    rw [project,project,Term.subst_instantiate,openBody,Term.subst,Term.subst,erase,erase]
    cases q <;> exact .beta
  | @rule t _ e =>
    obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp e
    have k := forwardRoot ok (step_subst fixed h)
    have eq : project ρ (patch ds t) = project ρ t := by
      rw [← projectErase ρ (patch ds _),patch_same,projectErase]
    change root ds (project ρ _) = some (project ρ w) at k
    rw [eq] at k
    rw [projectErase]
    exact .inr (.rule k)
  | left _ ih =>
    simp only [project,Term.subst,erase] at ih ⊢
    rcases ih with h|h
    · left; rw [h]
    · exact .inr (.left h)
  | right nz _ ih =>
    simp only [project,Term.subst,erase,ite_eq_right nz] at ih ⊢
    rcases ih with h|h
    · left; rw [h]
    · exact .inr (.right nz h)

/-- Decide whether this application forces its live operand before contraction. -/
def force (ds : Library d) (strategy : Strategy) (f : Term (d+n)) : Bool :=
  match strategy with
  | .eagerArms => true
  | .strict =>
    match Usage.scan (signature ds) f with
    | .pending .. | .collecting .. => false
    | _ => true
  | .name =>
    match view (d := d) f [] with
    | none => false
    | some (j,xs) =>
      match lookup (program ds) j with
      | none => false
      | some r => xs.map Prod.fst == r.grades

structure Tick (ds : Library d) (ρ : Store d n) (t : Term (d+n)) where
  event : Event n
  next : Term (d+n)
  valid : Transition ds ρ t event next

/-- Select the current root step once demanded operands have stopped. -/
def contract (ds : Library d) (ρ : Store d n) (q : Grade) (f x : Term (d+n)) :
    Option (Tick ds ρ (.app q f x)) := by
  match h : root ds (.app q f x) with
  | some t => exact some ⟨.rule,t,.rule h⟩
  | none =>
    cases f with
    | lam p A b =>
      by_cases e : q = p ∧ A = dummy
      · obtain ⟨rfl,rfl⟩ := e
        exact some ⟨.beta,_,.beta⟩
      · exact none
    | _ => exact none

/-- Left-to-right strict evaluation delays the shared method group.
Name evaluation enters an operand only at a complete eliminator or
observer prefix, forcing its scrutinee or receiver.
Eager arms are a deliberately bad control. -/
def tick (ds : Library d) (strategy : Strategy) (ρ : Store d n)
    (t : Term (d+n)) : Option (Tick ds ρ t) :=
  match t with
  | .var i =>
    if h : i.val < n then
      let j : Fin n := ⟨i.val,h⟩
      some ⟨.read j,head (ρ j),.read j⟩
    else none
  | .app q f x =>
    match tick ds strategy ρ f with
    | some s => some ⟨s.event,.app q s.next x,.left s.valid⟩
    | none =>
      if live : q ≠ .zero ∧ force ds strategy f = true then
        match tick ds strategy ρ x with
        | some s => some ⟨s.event,.app q f s.next,.right live.1 s.valid⟩
        | none => contract ds ρ q f x
      else contract ds ρ q f x
  | _ => none
termination_by sizeOf t

structure Trace (ds : Library d) (ρ : Store d n) (t : Term (d+n)) where
  stop : Term (d+n)
  events : List (Event n)
  path : admit ds = true → Moves ds (n := 0) (project ρ t) (project ρ stop)

private def prepend (s : Tick ds ρ x) (r : Trace ds ρ s.next) : Trace ds ρ x :=
  ⟨r.stop,s.event :: r.events,by
    intro ok
    rcases s.valid.sound ok with h|h
    · rw [h]; exact r.path ok
    · exact (.snoc .nil h : Moves ds (n := 0) _ _).trans (r.path ok)⟩

/-- None is exhaustion. A stopped term may be stuck, so require an
independent decoder at the observation boundary. -/
def run (ds : Library d) (strategy : Strategy) (ρ : Store d n)
    (t : Term (d+n)) : Nat → Option (Trace ds ρ t)
  | 0 => none
  | k+1 =>
    match tick ds strategy ρ t with
    | none => some ⟨t,[],fun _ => .nil⟩
    | some s => (run ds strategy ρ s.next k).map (prepend s)

def reads (events : List (Event n)) : List (Fin n) :=
  events.filterMap fun e => match e with
    | .read i => some i
    | _ => none

def honors (u : Budget n) (log : List (Fin n)) : Bool :=
  (List.finRange n).all fun i =>
    match u i with
    | .zero => log.countP (fun j => j.val == i.val) == 0
    | .one => log.countP (fun j => j.val == i.val) == 1
    | .many => true

/-- Return the actual stopped term, including any residual slots. A
closed observation requires a literal constructor result in that term. -/
def observe (ds : Library d) (s : Strategy) (ρ : Store d n) (t : Term (d+n)) (fuel : Nat) :=
  (run ds s ρ (erase t) fuel).map fun r => (r.stop,reads r.events)

theorem observe_path {s : Strategy} {fuel} {log} (ok : admit ds = true)
    (h : observe ds s ρ x fuel = some (y,log)) :
    Moves ds (n := 0) (project ρ x) (project ρ y) := by
  obtain ⟨r,_,eq⟩ := Option.map_eq_some_iff.mp h
  have k := r.path ok
  rw [projectErase] at k
  cases eq
  exact k

end Linea.Core.Mixed.Runtime
