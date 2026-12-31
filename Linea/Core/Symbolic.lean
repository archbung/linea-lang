import Linea.Core.Levels
import Linea.Core.Specialize

/-! Check the literal formation premises for every assignment of level
parameters. The symbolic syntax is local to validation. Ordinary terms
keep their numeric levels after specialization. -/
namespace Linea.Core
namespace Scheme

inductive Expr (p : Nat) : Nat → Type where
  | var {n} (i : Fin n) : Expr p n
  | univ {n} (u : Level p) : Expr p n
  | pi {n} (q : Grade) (a : Expr p n) (b : Expr p (n+1)) : Expr p n
  | lam {n} (q : Grade) (a : Expr p n) (b : Expr p (n+1)) : Expr p n
  | app {n} (q : Grade) (t x : Expr p n) : Expr p n

variable {p n m : Nat}
abbrev Val (p : Nat) := Fin p → Nat
abbrev Labels (p : Nat) := Nat → Level p
def assign (L : Labels p) (ρ : Val p) := fun i => (L i).eval ρ

namespace Expr

def read (L : Labels p) {n} : Term n → Expr p n
  | .var i => .var i
  | .univ u => .univ (L u)
  | .pi q a b => .pi q (read L a) (read L b)
  | .lam q a t => .lam q (read L a) (read L t)
  | .app q t x => .app q (read L t) (read L x)

def atLevels (ρ : Val p) {n} : Expr p n → Term n
  | .var i => .var i
  | .univ u => .univ (u.eval ρ)
  | .pi q a b => .pi q (atLevels ρ a) (atLevels ρ b)
  | .lam q a t => .lam q (atLevels ρ a) (atLevels ρ t)
  | .app q t x => .app q (atLevels ρ t) (atLevels ρ x)

theorem at_read (L : Labels p) (ρ : Val p) (t : Term n) :
    (read L t).atLevels ρ = t.levels (assign L ρ) := by
  induction t <;> simp only [read,atLevels,Term.levels,assign, *]

def eq {n} : Expr p n → Expr p n → Bool
  | .var i, .var j => decide (i = j)
  | .univ u, .univ v => u.equal v
  | .pi q a b, .pi r c e | .lam q a b, .lam r c e =>
      decide (q = r) && eq a c && eq b e
  | .app q t x, .app r v y => decide (q = r) && eq t v && eq x y
  | _, _ => false

theorem agrees (ρ : Val p) {x y : Expr p n} (h : eq x y = true) :
    x.atLevels ρ = y.atLevels ρ := by
  induction x <;> cases y <;> simp only [eq,Bool.and_eq_true,
    decide_eq_true_iff,Bool.false_eq_true] at h <;> try contradiction
  case var.var => rw [h]
  case univ.univ => simp only [atLevels,(Level.equal_iff _ _).mp h ρ]
  all_goals
    rename_i _ _ _ i j _ _ _
    rw [atLevels,atLevels,h.1.1,i h.1.2,j h.2]

def rename {n m} (r : Ren n m) : Expr p n → Expr p m
  | .var i => .var (r i)
  | .univ u => .univ u
  | .pi q a b => .pi q (rename r a) (rename r.lift b)
  | .lam q a t => .lam q (rename r a) (rename r.lift t)
  | .app q t x => .app q (rename r t) (rename r x)

def lift (s : Fin n → Expr p m) : Fin (n+1) → Expr p (m+1) :=
  Slot.cons (.var 0) (fun i => (s i).rename Fin.succ)

def subst {n m} (s : Fin n → Expr p m) : Expr p n → Expr p m
  | .var i => s i
  | .univ u => .univ u
  | .pi q a b => .pi q (subst s a) (subst (lift s) b)
  | .lam q a t => .lam q (subst s a) (subst (lift s) t)
  | .app q t x => .app q (subst s t) (subst s x)

def openAt (b : Expr p (n+1)) (x : Expr p n) := b.subst (Fin.cases x Expr.var)

variable (ρ : Val p)

theorem at_rename (x : Expr p n) (r : Ren n m) :
    (x.rename r).atLevels ρ = (x.atLevels ρ).rename r := by
  induction x generalizing m <;> simp only [rename,atLevels,Term.rename, *]

theorem at_lift (s : Fin n → Expr p m) :
    (fun i => (lift s i).atLevels ρ) = Subst.lift (fun i => (s i).atLevels ρ) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact at_rename ρ _ _

theorem at_subst (x : Expr p n) (s : Fin n → Expr p m) :
    (x.subst s).atLevels ρ = (x.atLevels ρ).subst (fun i => (s i).atLevels ρ) := by
  induction x generalizing m <;> simp only [subst,atLevels,Term.subst, *,at_lift]

theorem at_open (b : Expr p (n+1)) (x : Expr p n) :
    (b.openAt x).atLevels ρ = (b.atLevels ρ).instantiate (x.atLevels ρ) := by
  rw [openAt,at_subst,Term.instantiate]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

abbrev Ctx (p n : Nat) := Fin n → Expr p n
def push (Γ : Ctx p n) (a : Expr p n) : Ctx p (n+1) :=
  Slot.cons (a.rename Fin.succ) (fun i => (Γ i).rename Fin.succ)

def context (Γ : Ctx p n) : Context n := fun i => (Γ i).atLevels ρ

theorem at_push (Γ : Ctx p n) (a : Expr p n) :
    context ρ (push Γ a) = Context.push (context ρ Γ) (a.atLevels ρ) := by
  funext i
  cases i using Fin.cases <;> simp only [context,push,Context.push,Slot.cons_zero,Slot.cons_succ,
    at_rename,Term.weaken]

def inferWith (fits : ∀ {n}, Expr p n → Expr p n → Bool) {n} (Γ : Ctx p n) : Expr p n → Option (Expr p n)
  | .var i => some (Γ i)
  | .univ u => some (.univ (.succ u))
  | .pi _ a b => do
    let .univ u ← inferWith fits Γ a | none
    let .univ v ← inferWith fits (push Γ a) b | none
    return .univ (.max u v)
  | .lam q a t => do
    let .univ _ ← inferWith fits Γ a | none
    let b ← inferWith fits (push Γ a) t
    return .pi q a b
  | .app q t x => do
    let .pi r a b ← inferWith fits Γ t | none
    let c ← inferWith fits Γ x
    if q = r ∧ fits c a then some (openAt b x) else none

abbrev infer {n} (Γ : Ctx p n) (t : Expr p n) := inferWith eq Γ t

theorem infer_sound {Γ : Ctx p n} {t a : Expr p n} (h : infer Γ t = some a) :
    Literal.infer (context ρ Γ) (t.atLevels ρ) = some (a.atLevels ρ) := by
  unfold infer at h
  induction t with
  | var | univ => rw [inferWith] at h; cases h; rfl
  | pi q x y ih jh | lam q x y ih jh =>
    rw [inferWith] at h
    obtain ⟨z,hx,h⟩ := Option.bind_eq_some_iff.mp h
    cases z <;> try contradiction
    obtain ⟨w,hy,h⟩ := Option.bind_eq_some_iff.mp h
    first | cases h | cases w <;> cases h
    all_goals
      simp only [atLevels,Literal.infer,ih hx,← at_push,jh hy, Level.eval]
  | app q t x ih jh =>
    rw [inferWith] at h
    obtain ⟨z,ht,h⟩ := Option.bind_eq_some_iff.mp h
    cases z <;> try contradiction
    obtain ⟨w,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i e
    cases h
    rw [atLevels,Literal.infer,ih ht,jh hx,atLevels,at_open,agrees ρ e.2]
    simp only [e.1, and_self, ite_true]
end Expr
end Scheme
end Linea.Core
