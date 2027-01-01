import Linea.Core.Mixed.Action

/-! The generated action commutes with open substitution. The local
images may coincide, since the generator inspects only formal rows.
See `action_subst` and the renaming instance `action_rename`. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d k n m : Nat} {b c : Bool} {σ : Subst (d+n) (d+m)}

theorem replyType_subst (p : Reply d b k) (s : Subst (d+k) (d+n)) (S : Term (d+n)) :
    (replyType p s S).subst σ =
      replyType p (fun i => (s i).subst σ) (S.subst σ) := by
  induction p generalizing n m with
  | direct i => exact index_subst i S s
  | bind q a p ih =>
    rw [replyType, replyType, Term.subst, Term.subst_subst, ih (n := n+1) (m := m+1),
      Term.subst_weaken, Subst.lift_comp s σ]
    rfl

theorem replyAction_subst (p : Reply d b k) (s : Subst (d+k) (d+n)) (g x : Term (d+n)) :
    (replyAction p s g x).subst σ =
      replyAction p (fun i => (s i).subst σ) (g.subst σ) (x.subst σ) := by
  induction p generalizing n m with
  | direct i => rw [replyAction, Term.subst, index_subst, replyAction]
  | bind q a p ih =>
    rw [replyAction, replyAction, Term.subst, Term.subst_subst, ih (n := n+1) (m := m+1),
      Term.subst, Term.subst_weaken, Term.subst_weaken, Subst.lift_comp s σ]
    rfl

theorem rowAction_subst (row : ResponseRow d c b k) (s : Subst (d+k) (d+n))
    (S g ctor : Term (d+n)) :
    (rowAction row s S g ctor).subst σ =
      rowAction row (fun i => (s i).subst σ) (S.subst σ) (g.subst σ) (ctor.subst σ) := by
  induction row generalizing n m with
  | result i => rfl
  | field q a rest ih =>
    simp only [rowAction, Term.subst, Term.subst_subst, ih (n := n+1) (m := m+1),
      Term.subst_weaken, Subst.lift_comp s σ]
    rfl
  | child q p rest ih =>
    simp only [rowAction, Term.subst, replyType_subst, ih (n := n+1) (m := m+1),
      replyAction_subst (n := n+1) (m := m+1),
      Term.subst_weaken, Subst.lift_comp s σ]
    rfl

theorem Layer.actuals_subst (L : Layer d k) (s : Subst (d+k) (d+n)) (X : Term (d+n)) :
    replace σ (L.actuals s X) = L.actuals (fun i => (s i).subst σ) (X.subst σ) := by
  simp only [Layer.actuals, replace, List.map_append, List.map_take, List.map_drop,
    List.map_cons, List.map_nil, List.map_map, Function.comp_def, Term.subst_subst]

theorem methodActions_subst (h : Fixed σ) (indexed : Bool) (carrier : Nat) (D T : Family d)
    (env : Subst (d+D.arity) (d+n)) (args : Args (d+n)) (S g : Term (d+n))
    (as' : List D.Ctor) (ts : List T.Ctor) (f : Term (d+n)) :
    (methodActions indexed carrier D T env args S g as' ts f).map (Term.subst σ) =
      methodActions indexed carrier D T (fun i => (env i).subst σ) (replace σ args)
        (S.subst σ) (g.subst σ) as' ts (f.subst σ) := by
  induction as' generalizing ts f with
  | nil => cases ts <;> rfl
  | cons a as' ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases e : mark indexed carrier D a with
      | none => simp only [methodActions, e]; rfl
      | some row =>
        simp only [methodActions, e, Option.bind_eq_bind, Option.bind_some]
        rw [ih, Term.subst, rowAction_subst, apply_subst]
        simp only [Key.term, Term.subst, h t.key.level]
        rfl

private theorem mapResult {α β γ δ : Type} {x : Option α} {y : Option β}
    {f : α → γ} {g : β → δ} {v : γ → δ} (u : α → β) (eq : x.map u = y)
    (comm : ∀ a, v (f a) = g (u a)) :
    (do let a ← x; return f a).map v = (do let b ← y; return g b) := by
  subst y
  cases x with
  | none => rfl
  | some a => exact congrArg some (comm a)

private theorem mapLookup {α β γ : Type} {x : Option α} {f : α → Option β}
    {g : α → Option γ} {v : β → γ} (comm : ∀ a, (f a).map v = g a) :
    (x >>= f).map v = (x >>= g) := by
  cases x with
  | none => rfl
  | some a => exact comm a

theorem layerAction_subst (h : Fixed σ) (indexed : Bool) (cat : Catalog d) (v : Nat)
    (L : Layer d k) (s : Subst (d+k) (d+n)) (S R g x : Term (d+n)) :
    (layerAction indexed cat v L s S R g x).map (Term.subst σ) =
      layerAction indexed cat v L (fun i => (s i).subst σ)
        (S.subst σ) (R.subst σ) (g.subst σ) (x.subst σ) := by
  unfold layerAction
  apply mapLookup
  intro D
  apply mapLookup
  intro T
  apply mapLookup
  intro r
  dsimp only
  apply mapResult (Term.subst σ)
  · rw [methodActions_subst h]
    cases D.index <;>
      simp only [Term.subst, Term.subst_weaken, Term.subst_subst, apply_subst,
        parameters_subst h, Layer.actuals_subst, Key.term, h r.key.level,
        h D.key.level, h T.key.level] <;>
      rfl
  · intro f
    cases L.selector <;> simp only [Term.subst, Term.subst_subst]

theorem action_subst (h : Fixed σ) (cat : Catalog d) (v : Nat)
    (res : Result d b k) (s : Subst (d+k) (d+n)) (S R g x : Term (d+n)) :
    (action cat v res s S R g x).map (Term.subst σ) =
      action cat v res (fun i => (s i).subst σ)
        (S.subst σ) (R.subst σ) (g.subst σ) (x.subst σ) := by
  induction res generalizing n m with
  | fixed => rfl
  | direct i => simp only [action, Option.map_some, Term.subst, index_subst]
  | layer L => exact layerAction_subst h b cat v L s S R g x
  | request q a rest ih =>
    rw [action, action]
    apply mapResult (Term.subst (Subst.lift σ))
    · rw [ih h.lift, Subst.lift_comp s σ]
      simp only [Term.subst, Term.subst_weaken]
      rfl
    · intro body
      rw [Term.subst, Term.subst_subst]

theorem action_rename {r : Ren (d+n) (d+m)} (h : Ren.Fixed r) (cat : Catalog d) (v : Nat)
    (res : Result d b k) (s : Subst (d+k) (d+n)) (S R g x : Term (d+n)) :
    (action cat v res s S R g x).map (Term.rename r) =
      action cat v res (fun i => (s i).rename r)
        (S.rename r) (R.rename r) (g.rename r) (x.rename r) := by
  have eq : Term.subst (fun i => Term.var (r i)) = Term.rename r :=
    funext fun t => (t.rename_eq_subst r).symm
  simpa only [eq] using action_subst h.images cat v res s S R g x

end Linea.Core.Mixed
