import Linea.Core.Mixed.LayerTypedSpine
import Linea.Core.Mixed.ObserveTypedSpine
import Linea.Core.Mixed.ReceiverInject

/-! Recover the observer principal type and the sort of its answer
after replacing the erased observer arguments with the producer's. -/
namespace Linea.Core.Mixed.Observation
open Dispatch
variable {d n k : Nat} {ds : Library d} {Γ : Context (d+n)} {B : Receiver d}
  {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
  {p : Method d B.index.isSome (depth B.arity B.index.isSome) × Nat}
  {A x : Term (d+n)} {xs ys : Args (d+n)}

def formals (params : Parameters d k) :
    (a : Option (Term (d+k))) → Parameters d (depth k a.isSome)
  | none => params
  | some a => params.snoc a

def domain (B : Receiver d) := Receiver.atIndex (d := d) B.index.isSome B.head

def answer (cat : Catalog d) (B : Receiver d)
    (m : Method d B.index.isSome (depth B.arity B.index.isSome)) :=
  resultType cat none (underMethodIndex (d := d) B.index.isSome B.head) Term.var m.result

private def resultVars (d k : Nat) (b : Bool) :
    Subst (d+depth k b) (d+depth k b) :=
  match b with
  | false => Term.var
  | true => Subst.lift (Term.var (n := d+k))

private def lifted (b : Bool) (R : Term (d+k)) : Term (d+depth k b) :=
  match b with
  | false => R.subst Term.var
  | true => R.subst (fun i => .var i.succ)

private theorem liftedEq (b : Bool) (R : Term (d+k)) :
    underMethodIndex (d := d) b R = lifted (d := d) b R := by
  cases b with
  | false => exact R.subst_var.symm
  | true => exact R.rename_eq_subst _

private theorem varsEq (d k : Nat) (b : Bool) :
    @Term.var (d+depth k b) = resultVars d k b := by
  cases b with
  | false => rfl
  | true => exact Subst.lift_var.symm

private theorem domainEq (b : Bool) (R : Term (d+k)) :
    Receiver.atIndex (d := d) b R =
    (match (motive := (z : Bool) → Term (d+depth k z)) b with
      | false => R.subst Term.var
      | true => Term.app .zero (R.subst (fun i => .var i.succ)) (.var (0 : Fin (d+k+1)))) := by
  cases b with
  | false => exact R.subst_var.symm
  | true => exact congrArg (fun t => Term.app .zero t (.var (0 : Fin (d+k+1)))) (R.rename_eq_subst _)

private def formalVars (params : Parameters d k) :
    (a : Option (Term (d+k))) → Parameters d (depth k a.isSome)
  | none => params
  | some a => params.snoc (a.subst Term.var)

private theorem formalEq (p : Parameters d k) (a : Option (Term (d+k))) :
    formals p a = formalVars p a := by
  cases a <;> simp only [formals,formalVars,Term.subst_var] <;> rfl

theorem observerEq (cat : Catalog d) (B : Receiver d)
    (m : Method d B.index.isSome (depth B.arity B.index.isSome)) :
    observerType cat B m = (formals B.params B.index).bind
      (.pi m.grade (domain B) (answer cat B m).weaken) := by
  unfold answer domain
  rw [formalEq,liftedEq (d := d),varsEq d B.arity B.index.isSome,domainEq (d := d)]
  cases B with
  | mk id key k params index level methods roll intros => cases index <;> rfl

theorem rollEq (cat : Catalog d) (B : Receiver d) :
    rollType cat B = (formals B.params B.index).bind
      (B.methods.foldr (fun m t => Term.pi .one (answer cat B m) t.weaken) (domain B)) := by
  unfold answer domain
  rw [formalEq,liftedEq (d := d),varsEq d B.arity B.index.isSome,domainEq (d := d)]
  cases B with
  | mk id key k params index level methods roll intros => cases index <;> rfl

theorem receiverEq (B : Receiver d) :
    receiverType B = (formals B.params B.index).bind (.univ B.level) := by
  cases B with
  | mk id key k params index level methods roll intros => cases index <;> rfl

theorem observerEntry (hb : Block.codata B ∈ ds) (hm : m ∈ B.methods) :
    (m.key,(formals B.params B.index).bind
      (.pi m.grade (domain B) (answer (catalog ds) B m).weaken)) ∈ entries ds := by
  rw [← observerEq]
  exact List.mem_flatMap.mpr ⟨_,hb,List.mem_cons_of_mem _
    (List.mem_append_left _ (List.mem_map_of_mem (f := fun z =>
      (z.key,observerType (catalog ds) B z)) hm))⟩

theorem domainApply {s : Subst (d+depth B.arity B.index.isSome) (d+n)} (hs : Fixed s) :
    (domain B).subst s = many .zero B.key.term ((formals B.params B.index).values s) := by
  have head (r : Subst (d+B.arity) (d+n)) (hr : Fixed r) :
      B.head.subst r = many .zero B.key.term (B.params.values r) := by
    rw [Receiver.head,Core.Parameters.applied,Key.term,Term.subst,hr B.key.level]
    rfl
  unfold domain
  generalize B.index = a at s
  cases a with
  | none => exact head _ hs
  | some a =>
    change Subst (d+B.arity+1) (d+n) at s
    let r : Subst (d+B.arity) (d+n) := fun j => s j.succ
    have hr : Fixed r := by
      intro j
      unfold r
      rw [← Slot.decl_succ]
      exact hs j
    change (Term.app .zero B.head.weaken (.var (0 : Fin (d+B.arity+1)))).subst s =
      many .zero B.key.term (B.params.values r ++ [s (0 : Fin (d+B.arity+1))])
    rw [Term.subst,Term.weaken,Term.subst_rename,head r hr]
    unfold many uniform
    rw [List.map_append,Dispatch.append]
    rfl

theorem sorted (w : Ready ds Γ) (hb : Block.codata B ∈ ds) (hm : m ∈ B.methods)
    {s : Subst (d+depth B.arity B.index.isSome) (d+n)} (hs : Fixed s)
    (tx : Typed ds Γ x ((domain B).subst s)) :
    ∃ u, Typed ds Γ ((answer (catalog ds) B m).subst s) (.univ u) := by
  have h : Has ds Γ ((domain B).subst s) := by
    obtain ⟨u,h⟩ := tx.regular w.valid
    exact ⟨_,h⟩
  rw [domainApply hs] at h
  have mem : (B.key,receiverType B) ∈ entries ds := List.mem_flatMap.mpr
    ⟨_,hb,List.mem_cons_self⟩
  rw [receiverEq] at mem
  have ho := Layer.transfer w _ hs mem (observerEntry hb hm) h
  rw [Term.subst,Term.subst_weaken] at ho
  have t := w.apply ho tx (.refl _)
  rw [Term.instantiate_weaken] at t
  exact t.regular w.valid

theorem reconcile (w : Ready ds Γ) (hb : Block.codata B ∈ ds) (hm : m ∈ B.methods)
    (hx : xs.map Prod.fst = observerGrades B)
    (h : Typed ds Γ (.app m.grade (applyArgs m.key.term xs) x) A)
    {s : Subst (d+depth B.arity B.index.isSome) (d+n)} (hs : Fixed s)
    (tx : Principal ds Γ x ((domain B).subst s))
    {y : Term (d+n)} (ty : Typed ds Γ y ((answer (catalog ds) B m).subst s)) :
    Typed ds Γ y A := by
  have whole : Has ds Γ (.app m.grade (applyArgs m.key.term xs) x) := ⟨_,h⟩
  have pr := prefixTyped w _ (observerEntry hb hm) hx whole.fn
  rw [Term.subst,Term.subst_weaken] at pr
  obtain ⟨t,u⟩ := pr.advance w whole
  rw [Term.instantiate_weaken] at u
  have rel := Receiver.inject w.load hb hs (fixed xs) (tx.unique t)
  obtain ⟨_,reg⟩ := h.regular w.valid
  exact .conv ty reg ((rel.sub _).trans (u.unique h))

end Linea.Core.Mixed.Observation
