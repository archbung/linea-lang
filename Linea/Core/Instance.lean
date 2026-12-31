import Linea.Core.Scheme

/-! From uniform checking to a concrete Core judgment. The type comparison
can exhibit a common reduct by grade-matched beta steps under binders.
Exhausting the search does not prove inequivalence. -/
namespace Linea.Core.Scheme
variable {p d n : Nat}

namespace Expr
def contract (q : Grade) (t x : Expr p n) : Expr p n :=
  match t with
  | .lam r _ b => if q = r then b.openAt x else .app q t x
  | _ => .app q t x

def pass {n} : Expr p n → Expr p n
  | .app q t x => contract q (pass t) (pass x)
  | .lam q a b => .lam q (pass a) (pass b)
  | .pi q a b => .pi q (pass a) (pass b)
  | x => x

def reduce {n} (t : Expr p n) : Nat → Expr p n
  | 0 => t
  | k+1 => if t.eq t.pass then t else reduce t.pass k

def fits (fuel : Nat) {n} (a b : Expr p n) :=
  a.eq b || (a.reduce fuel).eq (b.reduce fuel)

variable (ds : Library d) (ρ : Val p)
theorem contract_conv (q : Grade) (t x : Expr p (d+n)) :
    Conv ds (n := n) (.app q (t.atLevels ρ) (x.atLevels ρ)) ((contract q t x).atLevels ρ) := by
  cases t <;> try exact .refl _
  rw [contract]
  split
  · rename_i h
    rw [h,atLevels,at_open]
    exact .red .beta
  · exact .refl _

theorem pass_conv {n} (t : Expr p (d+n)) :
    Conv ds (n := n) (t.atLevels ρ) (t.pass.atLevels ρ) := by
  cases t with
  | var | univ => exact .refl _
  | pi q a b => exact .pi q (pass_conv a) (pass_conv (n := n+1) b)
  | lam q a b => exact .lam q (pass_conv a) (pass_conv (n := n+1) b)
  | app q t x => exact .trans (.app q (pass_conv t) (pass_conv x)) (contract_conv ds ρ _ _ _)
termination_by sizeOf t

theorem reduce_conv (t : Expr p (d+n)) (fuel : Nat) :
    Conv ds (n := n) (t.atLevels ρ) ((t.reduce fuel).atLevels ρ) := by
  induction fuel generalizing t with
  | zero => exact .refl _
  | succ k ih =>
    rw [reduce]
    split
    · exact .refl _
    · exact .trans (pass_conv ds ρ t) (ih _)

theorem fits_conv {t x : Expr p (d+n)} {fuel : Nat} (ok : fits fuel t x = true) :
    Conv ds (n := n) (t.atLevels ρ) (x.atLevels ρ) := by
  rcases Bool.or_eq_true_iff.mp ok with h|h
  · rw [agrees ρ h]; exact .refl _
  · have left := reduce_conv (n := n) ds ρ t fuel
    rw [agrees ρ h] at left
    exact left.trans (reduce_conv ds ρ x fuel).symm

variable {ds} {fuel : Nat}
theorem typed {n} {Γ : Ctx p (d+n)} {t a : Expr p (d+n)}
    (g : Ready ds (n := n) (context ρ Γ)) (h : inferWith (fits fuel) Γ t = some a) :
    Typed ds (n := n) (context ρ Γ) (t.atLevels ρ) (a.atLevels ρ) := by
  cases t with
  | var => rw [inferWith] at h; cases h; exact .var
  | univ => rw [inferWith] at h; cases h; exact .univ
  | pi q x y | lam q x y =>
    rw [inferWith] at h
    obtain ⟨z,hx,h⟩ := Option.bind_eq_some_iff.mp h
    cases z <;> try contradiction
    obtain ⟨w,hy,h⟩ := Option.bind_eq_some_iff.mp h
    have dom := typed g hx
    rw [atLevels] at dom
    have v := g.push dom
    rw [← at_push] at v
    have body := typed (n := n+1) v hy
    rw [at_push] at body
    first
    | cases h
      obtain ⟨_,cod⟩ := body.regular (g.push dom).valid
      exact .lam dom cod body
    | cases w <;> cases h
      exact .pi dom body
  | app q t x =>
    rw [inferWith] at h
    obtain ⟨z,ht,h⟩ := Option.bind_eq_some_iff.mp h
    cases z <;> try contradiction
    obtain ⟨w,hx,h⟩ := Option.bind_eq_some_iff.mp h
    split at h <;> try contradiction
    rename_i e
    cases h
    rw [atLevels,at_open,e.1]
    exact g.apply (typed g ht) (typed g hx) (fits_conv ds ρ e.2)
termination_by sizeOf t
end Expr

/-- A definition after resolving its term binders and the global slots it
references. Open function arguments remain as binders in the term. -/
structure Definition (d : Nat) where
  term : Term d
  type : Term d

namespace Definition
open Specialize

def check (L : Labels p) (ds : Library d) (fuel : Nat) (e : Definition d) : Bool :=
  let Γ := fun i => Expr.read L (ds.types i)
  let infer := Expr.inferWith (Expr.fits fuel) Γ
  Usage.check (n := 0) ds.signature e.term Budget.empty &&
    match infer (Expr.read L e.type), infer (Expr.read L e.term) with
    | some (.univ _), some a => Expr.fits fuel a (Expr.read L e.type)
    | _, _ => false

theorem sound {L : Labels p} {ds : Library d} {fuel : Nat} {e : Definition d}
    (ρ : Val p) (ha : (table (assign L ρ) ds).admit = true) (h : check L ds fuel e = true) :
    Checker.Judgment (table (assign L ρ) ds) .empty (e.term.levels (assign L ρ))
      (e.type.levels (assign L ρ)) Budget.empty := by
  let f := assign L ρ
  have load := Library.loaded ha
  have alloc := (Bool.and_eq_true_iff.mp load).1
  rw [allocated] at alloc
  have ctx : Expr.context ρ (fun i => Expr.read L (ds.types i)) = (table f ds).types := by
    rw [types f alloc]
    exact funext fun _ => Expr.at_read _ _ _
  have ready : Ready (table f ds) (n := 0) (Expr.context ρ (fun i => Expr.read L (ds.types i))) := by
    erw [ctx]
    exact Locals.Valid.ready (l := .empty) trivial load
  unfold check at h
  dsimp only at h
  obtain ⟨paid,h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨ha,trivial,?_,?_⟩
  · split at h <;> try contradiction
    rename_i u a hu ht
    have ty := HasType.conv (Expr.typed ρ ready ht) (Expr.typed ρ ready hu)
      (Expr.fits_conv (table f ds) ρ h)
    erw [ctx,Expr.at_read,Expr.at_read] at ty
    exact ty
  · apply (Usage.check_iff _ _ _).mp
    rw [Usage.check,scan]
    exact paid

end Definition

/-- Each concrete result includes its own table. -/
structure Instance where
  size : Nat
  ds : Library size
  defs : List (Definition size)

def Instance.valid (x : Instance) :=
  x.ds.admit = true ∧ ∀ e ∈ x.defs,
    Checker.Judgment x.ds .empty e.term e.type Budget.empty

/-- Fixed allocation for one branch of a scheme. All declarations,
including unused definitions, must validate in this branch. -/
structure Layout (p : Nat) where
  size : Nat
  labels : Labels p
  ds : Library size
  defs : List (Definition size)

def Layout.emit (b : Layout p) (ρ : Val p) : Instance :=
  let f := assign b.labels ρ
  ⟨b.size,Specialize.table f b.ds,
    b.defs.map fun e => ⟨e.term.levels f,e.type.levels f⟩⟩

def Layout.check (b : Layout p) (xs : Apart p) (fuel : Nat) (es : Equalities p := []) :=
  admit b.labels xs b.ds es && b.defs.all (Definition.check b.labels b.ds fuel)

theorem Layout.soundUnder {b : Layout p} {xs : Apart p} {ρ : Val p} {fuel : Nat}
    {es : Equalities p} (facts : es.Hold ρ) (h : Valid xs ρ)
    (ok : b.check xs fuel es = true) : (b.emit ρ).valid := by
  obtain ⟨ha,defs⟩ := Bool.and_eq_true_iff.mp ok
  have good := admitUnder facts h ha
  refine ⟨good,?_⟩
  intro e he
  obtain ⟨defn,mem,rfl⟩ := List.mem_map.mp he
  exact Definition.sound ρ good (List.all_eq_true.mp defs defn mem)

theorem Layout.sound {b : Layout p} {xs : Apart p} {ρ : Val p} {fuel : Nat}
    (h : Valid xs ρ) (ok : b.check xs fuel = true) : (b.emit ρ).valid :=
  Layout.soundUnder (es := []) (by intro _ m; cases m) h ok

/-- Split on equality before allocating slots. Equal arguments can share
one block. Distinct answers may need two heads on that block. -/
inductive Plan (p : Nat) where
  | leaf (b : Layout p)
  | branch (u v : Level p) (same different : Plan p)

namespace Plan
def emit (ρ : Val p) : Plan p → Instance
  | .leaf b => b.emit ρ
  | .branch u v l r => if u.eval ρ = v.eval ρ then emit ρ l else emit ρ r

/-- A layout can assume v = r and also max u v ≠ max u r.
    Discharge such a leaf only with a proved contradiction. -/
private def visit (fuel : Nat) (xs : Apart p) (es : Equalities p) : Plan p → Bool
  | .leaf b => b.check xs fuel es || xs.any fun e => es.equal e.1 e.2
  | .branch u v l r => visit fuel xs ((u,v)::es) l && visit fuel ((u,v)::xs) es r

def check (fuel : Nat) (xs : Apart p) (q : Plan p) := visit fuel xs [] q

private theorem visit_sound {q : Plan p} {xs : Apart p} {es : Equalities p}
    {ρ : Val p} {fuel : Nat} (facts : es.Hold ρ)
    (h : Valid xs ρ) (ok : visit fuel xs es q = true) : (q.emit ρ).valid := by
  induction q generalizing xs es with
  | leaf =>
    rw [visit,Bool.or_eq_true] at ok
    rcases ok with ok | bad
    · exact Layout.soundUnder facts h ok
    · obtain ⟨e,mem,eq⟩ := List.any_eq_true.mp bad
      exact (h e mem (Equalities.equal_sound facts eq)).elim
  | branch u v l r i j =>
    rw [visit,Bool.and_eq_true] at ok
    rw [emit]
    split
    · rename_i same
      apply i _ h ok.1
      intro pair mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact same
      · exact facts _ old
    · rename_i diff
      apply j facts _ ok.2
      intro pair mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact diff
      · exact h _ old

theorem sound {q : Plan p} {xs : Apart p} {ρ : Val p} {fuel : Nat}
    (h : Valid xs ρ) (ok : q.check fuel xs = true) : (q.emit ρ).valid :=
  visit_sound (es := []) (by intro _ m; cases m) h ok

theorem instantiate {q : Plan p} {fuel : Nat} (ok : q.check fuel [] = true) (ρ : Val p) :
    (q.emit ρ).valid :=
  sound (by intro x hx; cases hx) ok
end Plan
end Linea.Core.Scheme
