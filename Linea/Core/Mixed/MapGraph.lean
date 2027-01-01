import Linea.Core.Mixed.Total
import Linea.Core.Semantics.Operations

/-! Graph action on arbitrary offers. Only the constructors and
eliminators of the resolved data instances have prescribed values.
The selector is erased by the graph of an indexed eliminator, while
requests and replies remain arguments to the offered functions. -/
namespace Linea.Core.Mixed.MapGraph
open Semantics Domain Operations
variable {d n k : Nat} {b c : Bool}

def Pin (cat : Catalog d) (e : Val (d+n)) : Prop :=
  ∀ a ∈ cat, (∀ c ∈ a.family.ctors, e (Slot.decl c.key.level) = ctor a.family c) ∧
    (∀ r ∈ a.family.rules, e (Slot.decl r.key.level) = elim r.owner)

theorem Pin.push {cat : Catalog d} {e : Val (d+n)} (p : Pin cat e) (x : D) :
    Pin (n := n+1) cat (Domain.push e x) := by
  intro a ha
  constructor <;> intro i hi <;> rw [Slot.decl_succ]
  · exact (p _ ha).1 _ hi
  · exact (p _ ha).2 _ hi

def direct (i : Index d b k) (e : Val (d+k)) (g x : D) : D :=
  match i with
  | .none => app g x
  | .atTerm j => app (app g (den j e)) x

def reply {k : Nat} (p : Reply d b k) (e : Val (d+k)) (g x : D) : D :=
  match p with
  | .direct i => direct i e g x
  | .bind _ _ rest => lam fun a => reply rest (push e a) g (app x a)

/-- The suffix sees each original field once. Replies are scoped
inside the image of a marked field. -/
def method {k : Nat} (row : ResponseRow d c b k) (e : Val (d+k)) (g f : D) : D :=
  match row with
  | .result _ => f
  | .field _ _ rest => lam fun x => method rest (push e x) g (app f x)
  | .child _ p rest => lam fun x => method rest (push e x) g (app f (reply p e g x))

def arms (b : Bool) (j : Nat) (F T : Family d) (e : Val (d+F.arity)) (g : D) :
    List F.Ctor → List T.Ctor → List D
  | a :: as', t :: ts =>
    let f := bundle (Dispatch.fieldGrades t.fields).length (make t.fields (pos T t))
    ((mark b j F a).map (fun row => method row e g f)).getD emp ::
      arms b j F T e g as' ts
  | _, _ => []

def actuals (L : Layer d k) (e : Val (d+k)) (S : D) : List D :=
  let fixed := L.args.map fun a => den a e
  fixed.take L.carrier ++ [S] ++ fixed.drop L.carrier

def params (m : Nat) (L : Layer d k) (e : Val (d+k)) (S : D) : Val (d+m) :=
  Slot.split (fun i => ((actuals L e S)[m-1-i.val]?).getD (atom (.u 0)))
    (fun j => e (Slot.decl j))

def layer (b : Bool) (cat : Catalog d) (v : Nat) (L : Layer d k)
    (e : Val (d+k)) (S g x : D) : D :=
  match resolve cat (L.source v), resolve cat L.target with
  | some F, some T =>
    let ms := pack (arms b L.carrier F T (params F.arity L e S) g F.ctors T.ctors)
    choose (recG F ms) F.ctors ms (R (R x))
  | _, _ => emp

def act (cat : Catalog d) (v : Nat) {k : Nat} (res : Result d b k)
    (e : Val (d+k)) (S g x : D) : D :=
  match res with
  | .fixed _ => x
  | .direct i => direct i e g x
  | .layer L => layer b cat v L e S g x
  | .request _ _ rest => lam fun a => act cat v rest (push e a) S g (app x a)

end Linea.Core.Mixed.MapGraph
