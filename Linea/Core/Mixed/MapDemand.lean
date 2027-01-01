import Linea.Core.Mixed.MapDemandRows
import Linea.Core.Mixed.Choice
import Linea.Core.Mixed.Total
import Linea.Core.Mixed.ActionSubst

/-! Scan the generated map in its loaded signature. Recover the
eliminator's erased prefix and number of alternatives from the two
resolved data declarations. The scrutinee is paid separately. -/
namespace Linea.Core.Mixed
open Budget Usage Dispatch MapDemand
variable {d n k : Nat} {b c : Bool} {ds : Library d}
  {g x t : Term (d+n)} {a u : Budget n}

private theorem marked_nonrecursive {fields : Fields d c k} {row : ResponseRow d c b k}
    {j : Nat} {ok : Fin (d+k) → Bool} (h : markFields b j ok fields = some row) :
    fields.recursive = false := by
  induction fields generalizing j with
  | result => rfl
  | child => contradiction
  | field q A rest ih =>
    rw [Fields.recursive]
    rw [markFields] at h
    split at h
    · obtain ⟨_,ht,_⟩ := Option.map_eq_some_iff.mp h
      exact ih ht
    · obtain ⟨_,_,hp⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,ht,_⟩ := Option.bind_eq_some_iff.mp hp
      exact ih ht

private theorem aligned_source {D T : Family d} {v w carrier : Nat}
    (h : aligned b carrier D T v w = true) :
    T.arity = D.arity ∧ D.recursive = false := by
  constructor
  · unfold aligned at h
    split at h
    · assumption
    · contradiction
  · rw [Family.recursive, List.any_eq_false]
    intro m hm
    obtain ⟨_,hrow⟩ := Option.isSome_iff_exists.mp ((aligned_marks h).1 m hm)
    obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp hrow
    exact Bool.eq_false_iff.mp (marked_nonrecursive tail)

private theorem resolved_data {id : InstanceId} {D : Family d}
    (h : resolve (catalog ds) id = some D) :
    ∃ i : Instance d, Block.data i ∈ ds ∧ i.family = D := by
  obtain ⟨i,found,e⟩ := Option.map_eq_some_iff.mp h
  refine ⟨i,?_,e⟩
  obtain ⟨blk,mem,eq⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
  cases blk <;> cases eq
  exact mem

private theorem erased_actuals (L : Layer d k) (s : Subst (d+k) (d+n)) (S : Term (d+n)) :
    ∃ ps, L.actuals s S = uniform .zero ps ∧ ps.length = L.args.length + 1 := by
  let xs := L.args.map (Term.subst s)
  refine ⟨xs.take L.carrier ++ [S] ++ xs.drop L.carrier,?_,?_⟩
  · simp only [Layer.actuals, uniform, xs, List.map_append, List.map_cons, List.map_nil,
      List.map_take, List.map_drop, List.map_map, Function.comp_def]
  · simp only [xs, List.length_append, List.length_take, List.length_drop, List.length_map,
      List.length_cons, List.length_nil]
    omega

/-- Recover the very list applied to the head, including an empty
list if the source has no constructors. Each arm uses the same budget. -/
private theorem method_payments {sig : Signature d} {D T : Family d} {carrier : Nat}
    {s : Subst (d+D.arity) (d+n)} {S f : Term (d+n)} {args : Args (d+n)}
    {src : List D.Ctor} {dst : List T.Ctor}
    (hg : Usage.Demand sig g a)
    (heads : ∀ j ∈ dst, Usage.Demand sig (applyArgs j.key.term args) empty)
    (h : methodActions b carrier D T s args S g src dst f = some t) :
    ∃ ms, ms.length = src.length ∧ t = many .one f ms ∧
      ∀ m ∈ ms, Usage.Demand sig m (scale .many a) := by
  induction src generalizing dst f with
  | nil =>
    cases dst with
    | nil => cases h; exact ⟨[],rfl,rfl,by simp⟩
    | cons => contradiction
  | cons i src ih =>
    cases dst with
    | nil => contradiction
    | cons j dst =>
      rw [methodActions] at h
      obtain ⟨row,_,next⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨ms,len,eq,paid⟩ := ih (fun c hc => heads c (.tail _ hc)) next
      refine ⟨rowAction row s S g (applyArgs j.key.term args) :: ms,
        congrArg Nat.succ len,eq,?_⟩
      rw [List.forall_mem_cons]
      exact ⟨by simpa only [add_empty] using rowAction_demand row s S hg (heads j (.head _)),
        paid⟩

private theorem eliminator_payment {D T : Family d} {r : Rule d} {carrier : Nat}
    {s : Subst (d+D.arity) (d+n)} {S P : Term (d+n)} {src dst : Args (d+n)}
    (ok : allocated ds = true) {fromId toId : InstanceId}
    (hd : resolve (catalog ds) fromId = some D)
    (ht : resolve (catalog ds) toId = some T)
    (hr : linearMode D T.universeLevel = some r) (nr : D.recursive = false)
    (args : ∃ ps, src = uniform .zero ps ∧ ps.length = D.arity)
    (targets : ∃ ps, dst = uniform .zero ps)
    (hg : Usage.Demand (signature ds) g a)
    (h : methodActions b carrier D T s dst S g D.ctors T.ctors
      (.app .zero (applyArgs r.key.term src) P) = some t) :
    Usage.Demand (signature ds) t (scale .many a) := by
  have heads : ∀ j ∈ T.ctors, Usage.Demand (signature ds) (applyArgs j.key.term dst) empty := by
    obtain ⟨i,mem,rfl⟩ := resolved_data ht
    obtain ⟨ps,rfl⟩ := targets
    exact fun _ hj => ordinary_paid (choice_ctor ok mem hj) ps
  obtain ⟨ms,len,eq,paid⟩ := method_payments hg heads h
  have group : (signature ds).choice r.key.level = D.group := by
    obtain ⟨i,mem,rfl⟩ := resolved_data hd
    exact choice_elim ok mem (List.mem_of_find?_eq_some hr)
  obtain ⟨ps,rfl,arity⟩ := args
  have chosen : (signature ds).choice r.key.level =
      if ms.length < 2 then none else some ⟨(ps ++ [P]).length, ms.length - 2⟩ := by
    simp [group, Family.group, nr, len, arity]
  rw [eq]
  have head : many .zero r.key.term (ps ++ [P]) =
      .app .zero (applyArgs r.key.term (uniform .zero ps)) P := by
    rw [many, uniform, List.map_append, Dispatch.append]
    rfl
  rw [← head]
  exact choice_paid chosen paid (reusable a)

variable {B : Receiver d} {I : Intro d} {s : Subst (d+k) (d+n)} {S R : Term (d+n)}

private theorem layerAction_demand {L : Layer d k}
    (ok : allocated ds = true) (hi : I ∈ B.intros)
    (valid : layerOK (catalog ds) B.key.level b B.level B.intros L = true)
    (hg : Usage.Demand (signature ds) g a) (hx : Usage.Demand (signature ds) x u)
    (h : layerAction b (catalog ds) I.level L s S R g x = some t) :
    Usage.Demand (signature ds) t (add (scale .many a) u) := by
  unfold layerAction at h
  obtain ⟨D,hd,rest⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨T,ht,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,hr,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨f,hf,eq⟩ := Option.bind_eq_some_iff.mp rest
  rw [layerOK,ht] at valid
  have pair := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 I hi
  rw [hd] at pair
  have ⟨arity,nr⟩ := aligned_source pair
  simp only [Bool.and_eq_true] at valid
  have count := Nat.eq_of_beq_eq_true valid.1.1.1.1.2
  obtain ⟨ps,src,len⟩ := erased_actuals L s S
  obtain ⟨qs,dst,_⟩ := erased_actuals L s R
  have paid := eliminator_payment ok hd ht hr nr
    ⟨ps,src,len.trans (count.trans arity)⟩ ⟨qs,dst⟩ hg hf
  cases eq
  apply applyOne _ hx
  cases L.selector with
  | none => exact paid
  | some => exact paid.erased _

private theorem result_payment {res : Result d b k}
    (ok : allocated ds = true) (hi : I ∈ B.intros)
    (valid : resultOK (catalog ds) B.key.level B.level B.intros res = true)
    (hg : Usage.Demand (signature ds) g a) (hx : Usage.Demand (signature ds) x u)
    (h : action (catalog ds) I.level res s S R g x = some t) :
    Usage.Demand (signature ds) t (add (scale .many a) u) := by
  induction res generalizing n with
  | fixed =>
    cases h
    exact Paid.widen hx ((reusable a).add fits_self)
  | direct i =>
    cases h
    have fit : Fits a (scale .many a) := by
      intro j
      unfold scale
      cases a j <;> decide
    exact Paid.widen (applyOne (applyIndex i s hg) hx) (fit.add fits_self)
  | layer L => exact layerAction_demand ok hi valid hg hx h
  | request q A rest ih =>
    rw [action] at h
    obtain ⟨body,hbody,eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    apply close
    rw [← underBinder, ← underMany]
    exact ih (n := n+1) (Bool.and_eq_true_iff.mp valid).2 hg.weaken (applyFresh q hx) hbody

variable {m : Method d B.index.isSome (depth B.arity B.index.isSome)}
  {env : Subst (d+depth B.arity B.index.isSome) (d+n)}

/-- A loaded method pays for the generated action at every open
environment. Only the callback and the input need live payments. -/
theorem action_demand (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hm : m ∈ B.methods) (hi : I ∈ B.intros)
    (hg : Usage.Demand (signature ds) g a) (hx : Usage.Demand (signature ds) x u)
    (h : action (catalog ds) I.level m.result env S R g x = some t) :
    Usage.Demand (signature ds) t (add (scale .many a) u) := by
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (receiver_formed ok hb).1).2 m hm
  exact result_payment (ordered ok) hi (Bool.and_eq_true_iff.mp valid).2 hg hx h

variable {body : Term (d+(depth B.arity B.index.isSome+3))}

/-- The compiled template uses its two live locals at ω and 1. All
other locals, including the seed carrier, receive an empty budget. -/
theorem template_demand (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hm : m ∈ B.methods) (hi : I ∈ B.intros)
    (ht : template (catalog ds) B m.result I = some body) :
    Usage.Demand (signature ds) body (extend .one (extend .many empty)) := by
  let j := depth B.arity B.index.isSome
  have eq : add (scale .many (extend .zero (extend .one (empty : Budget (j+1)))))
      (extend .one empty) = extend .one (extend .many empty) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [← eq]
  unfold template at ht
  exact action_demand ok hb hm hi (fresh (n := j+1) _).weaken (fresh (n := j+2) _) ht

/-- Loading alone supplies an actual template with the reusable
callback and linear input abstracted. Annotations are static. -/
theorem map_demand (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hm : m ∈ B.methods) (hi : I ∈ B.intros)
    (G : Term (d+(depth B.arity B.index.isSome+1)))
    (X : Term (d+(depth B.arity B.index.isSome+2))) :
    ∃ body, template (catalog ds) B m.result I = some body ∧
      Usage.Demand (signature ds) (.lam .many G (.lam .one X body)) empty := by
  obtain ⟨t,ht⟩ := template_total (receiver_formed ok hb).1 hm hi
  exact ⟨t,ht,close (close (template_demand ok hb hm hi ht))⟩

/-- Substituting the actual callback and input may identify their
captures. Scan the resulting action at the sum of their allowances. -/
theorem applyTemplate_demand (ok : load ds = true) (hb : Block.codata B ∈ ds)
    (hm : m ∈ B.methods) (hi : I ∈ B.intros)
    (ht : template (catalog ds) B m.result I = some body)
    (fixed : Fixed env) (S : Term (d+n))
    (hg : Usage.Demand (signature ds) g a) (hx : Usage.Demand (signature ds) x u) :
    Usage.Demand (signature ds) (applyTemplate body env S g x) (add (scale .many a) u) := by
  let j := depth B.arity B.index.isSome
  let σ : Subst (d+(j+3)) (d+n) := Slot.cons x (Slot.cons g (Slot.cons S env))
  have keep : Fixed σ := by
    intro i
    rw [Slot.decl_succ, Slot.decl_succ, Slot.decl_succ]
    exact fixed i
  unfold template at ht
  dsimp only at ht
  have h := congrArg (Option.map (Term.subst σ)) ht
  rw [action_subst keep, Option.map_some] at h
  exact action_demand ok hb hm hi hg hx h

end Linea.Core.Mixed
