import Linea.Core.Mixed.Mark

/-! Generate the ordinary Core expression for mapping an offer. The
source declaration supplies the eliminator and method domains. Its
aligned target supplies the answer family and constructor heads. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d : Nat} {b c : Bool}

def replyType {k n : Nat} (p : Reply d b k) (s : Subst (d+k) (d+n))
    (S : Term (d+n)) : Term (d+n) :=
  match p with
  | .direct i => i.applyTo S s
  | .bind q a rest => .pi q (a.subst s)
      (replyType (n := n+1) rest (Subst.lift s) S.weaken)

/-- Each reply goes both to the offered continuation and into the
environment used to compute the callback's erased successor index. -/
def replyAction {k n : Nat} (p : Reply d b k) (s : Subst (d+k) (d+n))
    (g x : Term (d+n)) : Term (d+n) :=
  match p with
  | .direct i => .app .one (i.applyTo g s) x
  | .bind q a rest => .lam q (a.subst s)
      (replyAction (n := n+1) rest (Subst.lift s) g.weaken (.app q x.weaken (.var 0)))

/-- Accumulate the target constructor application under the source
method binders. A marked field contributes one binder to the suffix,
regardless of how many replies it takes. -/
def rowAction {k n : Nat} (row : ResponseRow d c b k) (s : Subst (d+k) (d+n))
    (S g ctor : Term (d+n)) : Term (d+n) :=
  match row with
  | .result _ => ctor
  | .field q a rest => .lam q (a.subst s)
      (rowAction (n := n+1) rest (Subst.lift s) S.weaken g.weaken (.app q ctor.weaken (.var 0)))
  | .child q p rest =>
    let mapped := replyAction (n := n+1) p (fun i => (s i).weaken) g.weaken (.var 0)
    .lam q (replyType p s S)
      (rowAction (n := n+1) rest (Subst.lift s) S.weaken g.weaken (.app q ctor.weaken mapped))

def methodActions {n : Nat} (indexed : Bool) (carrier : Nat) (D T : Family d)
    (env : Subst (d+D.arity) (d+n)) (args : Args (d+n)) (S g : Term (d+n)) :
    List D.Ctor → List T.Ctor → Term (d+n) → Option (Term (d+n))
  | [], [], f => some f
  | a :: as', t :: ts, f => do
    let row ← mark indexed carrier D a
    let ctor := applyArgs t.key.term args
    let m := rowAction row env S g ctor
    methodActions indexed carrier D T env args S g as' ts (.app .one f m)
  | _, _, _ => none

/-- Abstract the motive's index independently of the actual selector.
Only the final elimination spine uses the selector from the offer. -/
def layerAction {k n : Nat} (indexed : Bool) (cat : Catalog d) (v : Nat) (L : Layer d k)
    (s : Subst (d+k) (d+n)) (S R g x : Term (d+n)) : Option (Term (d+n)) := do
  let D ← resolve cat (L.source v)
  let T ← resolve cat L.target
  let r ← linearMode D T.universeLevel
  let src := L.actuals s S
  let dst := L.actuals s R
  let env : Subst (d+D.arity) (d+n) := parameters D.arity src
  let A := applyArgs D.key.term src
  let B := applyArgs T.key.term dst
  let motive := match D.index with
    | none => Term.lam .zero A B.weaken
    | some a => Term.lam .zero (a.subst env)
        (.lam .zero (.app .zero A.weaken (.var 0)) (Term.app .zero B.weaken (.var 0)).weaken)
  let f ← methodActions indexed L.carrier D T env dst S g D.ctors T.ctors
    (.app .zero (applyArgs r.key.term src) motive)
  let elim : Term (d+n) := match L.selector with
    | none => f
    | some i => .app .zero f (i.subst s)
  return .app .one elim x

/-- Map a transition offer with callback g. Requests bind even when
their final result is fixed. A fixed function itself passes through. -/
def action {d k n : Nat} {b : Bool} (cat : Catalog d) (v : Nat) (res : Result d b k)
    (s : Subst (d+k) (d+n)) (S R g x : Term (d+n)) : Option (Term (d+n)) :=
  match res with
  | .fixed _ => some x
  | .direct i => some (.app .one (i.applyTo g s) x)
  | .layer L => layerAction b cat v L s S R g x
  | .request q a rest => do
    let body ← action (n := n+1) cat v rest (Subst.lift s) S.weaken R.weaken g.weaken
      (.app q x.weaken (.var 0))
    return .lam q (a.subst s) body

end Linea.Core.Mixed
