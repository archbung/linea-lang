import Linea.Core.Mixed.Declaration

/-! Generate the signatures of a receiver and its operations. The same
result telescope supplies a stored observation in `rollType` and a state
transition in `introType`. Only transitions use the source layer. -/
namespace Linea.Core.Mixed
variable {d k n : Nat} {b : Bool}

private def carrierType (D : Receiver d) (u : Nat) : Term (d+D.arity) :=
  match D.index with
  | none => .univ u
  | some a => .pi .zero a (.univ u)

def receiverType (D : Receiver d) : Term d :=
  D.params.bind (carrierType D D.level)

private def receiver (D : Receiver d) : Term (d+D.arity) :=
  D.params.applyTo D.key.term (fun j => .var (Slot.loc j))

/-- The method sees parameters and the optional index. The generated
operation may also bind a state family between them. Supply the method
substitution and the weakening of the operation's scope separately. -/
private def underIndex (s : RowSubst d k n) :
    (a : Option (Term (d+k))) →
    (∀ {p : Nat}, RowSubst d (depth k a.isSome) p → RowSubst d n p →
      Index d a.isSome p → Term (d+p)) → Term (d+n)
  | none, f => f s Term.var .none
  | some a, f => .pi .zero (a.subst s)
      (f (p := n+1) (Subst.lift s) (fun j => .var j.succ) (.atTerm (.var 0)))

/-- A request extends the scope of later requests and of the answer.
An unresolved reference is rejected at loading. -/
def resultType (cat : Catalog d) (source : Option Nat) {k n : Nat}
    (X : Term (d+n)) (s : RowSubst d k n) : Result d b k → Term (d+n)
  | .fixed a => a.subst s
  | .direct i => i.applyTo X s
  | .layer L =>
    let target := match source with
      | none => L.target
      | some v => L.source v
    match resolve cat target with
    | some F => L.apply F s X
    | none => .univ 0
  | .request q a r => .pi q (a.subst s)
      (resultType cat source (k := k+1) (n := n+1) X.weaken (Subst.lift s) r)

def observerType (cat : Catalog d) (D : Receiver d)
    (m : Method d D.index.isSome (depth D.arity D.index.isSome)) : Term d :=
  D.params.bind (underIndex (n := D.arity) Term.var D.index fun s w i =>
    let R := (receiver D).subst w
    .pi m.grade (i.applyTo R Term.var) (resultType cat none R s m.result).weaken)

/-- Each alternative is bound linearly. The roll's choice metadata
groups these adjacent domains in declaration order. -/
def rollType (cat : Catalog d) (D : Receiver d) : Term d :=
  D.params.bind (underIndex (n := D.arity) Term.var D.index fun s w i =>
    let R := (receiver D).subst w
    D.methods.foldr (fun m rest => .pi .one (resultType cat none R s m.result) rest.weaken)
      (i.applyTo R Term.var))

/-- Every reusable transition quantifies over its own current index.
The producer takes the initial index only after all transitions. -/
def introType (cat : Catalog d) (D : Receiver d) (i : Intro d) : Term d :=
  let params : RowSubst d D.arity (D.arity+1) := fun j => .var j.succ
  let finish := underIndex params D.index fun _ w j =>
    let R := (receiver D).weaken.subst w
    .pi .one (j.applyTo (w 0) Term.var) (j.applyTo R Term.var).weaken
  D.params.bind (.pi .zero (carrierType D i.level)
    (D.methods.foldr (fun m rest =>
      let step := underIndex params D.index fun s w j =>
        let S := w 0
        .pi .one (j.applyTo S Term.var) (resultType cat (some i.level) S s m.result).weaken
      .pi .many step rest.weaken) finish))

private def smallType (Γ : Context k) (u : Nat) (a : Term k) : Bool :=
  match Literal.infer Γ a with
  | some (.univ v) => decide (v ≤ u)
  | _ => false

/-- Bound the result at the receiver level. A direct successor lives
there by construction. Signature sorting checks its index. -/
def smallResult (cat : Catalog d) {k : Nat} (Γ : Context (d+k)) (u : Nat) :
    Result d b k → Bool
  | .fixed a => smallType Γ u a
  | .direct _ => true
  | .layer L =>
    match resolve cat L.target with
    | some F => decide (F.universeLevel ≤ u)
    | none => false
  | .request _ a r => smallType Γ u a &&
      smallResult cat (k := k+1) (Context.push Γ a) u r

private def smallMethods (cat : Catalog d) (Γ : Context (d+k)) (u : Nat) :
    (a : Option (Term (d+k))) → List (Method d a.isSome (depth k a.isSome)) → Bool
  | none, ms => ms.all fun m => smallResult cat Γ u m.result
  | some a, ms => smallType Γ u a &&
      ms.all fun m => smallResult cat (k := k+1) (Context.push Γ a) u m.result

def smallReceiver (cat : Catalog d) (Γ : Context d) (D : Receiver d) : Bool :=
  smallMethods cat (D.params.context Γ) D.level D.index D.methods

end Linea.Core.Mixed
