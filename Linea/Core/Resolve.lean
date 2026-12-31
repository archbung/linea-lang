import Linea.Core.Instance

/-! Choose one representative per declaration and evaluated tuple before
building the table. Positions refer to the original request list. There
is no requirement that symbolic level variables remain distinct. -/
namespace Linea.Core.Scheme
variable {p : Nat} {α β : Type}

structure Request (p : Nat) where
  origin : Nat
  levels : List (Level p)
  deriving DecidableEq

def Request.key (ρ : Val p) (r : Request p) :=
  (r.origin,r.levels.map (Level.eval ρ))

inductive Choice (p : Nat) (α : Type) where
  | pure (a : α)
  | branch (u v : Level p) (yes no : Choice p α)

namespace Choice

def run (ρ : Val p) : Choice p α → α
  | .pure x => x
  | .branch u v l r => if u.eval ρ = v.eval ρ then run ρ l else run ρ r

def bind (k : α → Choice p β) : Choice p α → Choice p β
  | .pure x => k x
  | .branch u v l r => .branch u v (bind k l) (bind k r)

theorem run_bind (ρ : Val p) (k : α → Choice p β) (t : Choice p α) :
    run ρ (bind k t) = run ρ (k (run ρ t)) := by
  induction t with
  | pure => rfl
  | branch u v l r i j => simp only [bind,run,i,j]; split <;> rfl

def test (u v : Level p) (yes no : Choice p α) :=
  if u.equal v then yes else if apart [] u v then no else branch u v yes no

theorem run_test (ρ : Val p) (u v : Level p) (yes no : Choice p α) :
    run ρ (test u v yes no) = if u.eval ρ = v.eval ρ then run ρ yes else run ρ no := by
  unfold test
  split
  · rename_i h
    rw [ite_eq_left ((Level.equal_iff _ _).mp h ρ)]
  split
  · rename_i h
    rw [ite_eq_right (apart_sound (ρ := ρ) (by intro a ha; cases ha) h)]
  rfl

def tuple (yes no : Choice p α) : List (Level p) → List (Level p) → Choice p α
  | [],[] => yes
  | u::us,v::vs => test u v (tuple yes no us vs) no
  | _,_ => no

theorem run_tuple (ρ : Val p) (yes no : Choice p α) (xs ys : List (Level p)) :
    run ρ (tuple yes no xs ys) =
      if xs.map (Level.eval ρ) = ys.map (Level.eval ρ) then run ρ yes else run ρ no := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [tuple]
  | cons x xs ih =>
    cases ys with
    | nil => simp [tuple]
    | cons y ys =>
      rw [tuple,run_test,ih]
      simp only [List.map_cons,List.cons.injEq]
      split <;> simp_all only [true_and,false_and,ite_false]

/-- Select the first occurrence, or the length for an absent request. -/
def resolve (x : Request p) : List (Request p) → Choice p Nat
  | [] => .pure 0
  | y::ys =>
    let next := bind (fun i => .pure (i+1)) (resolve x ys)
    if y.origin = x.origin then tuple (.pure 0) next y.levels x.levels else next

def position {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y::ys => if y = x then 0 else position x ys + 1

theorem at_position {α : Type} [DecidableEq α] {x : α} {xs : List α} (h : x ∈ xs) :
    xs[position x xs]? = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    rw [position]
    split
    · subst y
      rfl
    · rename_i ne
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne))

theorem run_resolve (ρ : Val p) (x : Request p) (xs : List (Request p)) :
    run ρ (resolve x xs) = position (x.key ρ) (xs.map (Request.key ρ)) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [resolve,List.map_cons,position]
    split
    · rename_i e
      rw [run_tuple]
      simp only [run_bind,ih,run,Request.key,Prod.mk.injEq,e,true_and]
    · rename_i e
      simp only [run_bind,ih,run,Request.key,Prod.mk.injEq,e,false_and,ite_false]

theorem binding (ρ : Val p) {x : Request p} {xs : List (Request p)} (h : x ∈ xs) :
    (xs.map (Request.key ρ))[run ρ (resolve x xs)]? = some (x.key ρ) := by
  rw [run_resolve]
  exact at_position (List.mem_map_of_mem h)

theorem alias_iff (ρ : Val p) {x y : Request p} {xs : List (Request p)}
    (hx : x ∈ xs) (hy : y ∈ xs) :
    run ρ (resolve x xs) = run ρ (resolve y xs) ↔ x.key ρ = y.key ρ := by
  constructor
  · intro h
    have e := binding ρ hx
    rw [h,binding ρ hy] at e
    exact (Option.some.inj e).symm
  · intro h
    rw [run_resolve,run_resolve,h]

def plan : Choice p (Layout p) → Plan p
  | .pure l => .leaf l
  | .branch u v l r => .branch u v (plan l) (plan r)

theorem emit_plan (ρ : Val p) (t : Choice p (Layout p)) :
    (plan t).emit ρ = (run ρ t).emit ρ := by
  induction t with
  | pure => rfl
  | branch u v l r i j => simp only [plan,Plan.emit,run,i,j]; split <;> rfl

end Choice
end Linea.Core.Scheme
