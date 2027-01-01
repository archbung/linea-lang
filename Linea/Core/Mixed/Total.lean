import Linea.Core.Mixed.Validation
import Linea.Core.Mixed.Compile

/-! Why compilation succeeds for a loaded table. Each method and
introduction supplies a demand for its layer, even under a request.
The demand supplies a linear eliminator and alignment supplies a
marked row for each corresponding pair of constructors. -/
namespace Linea.Core.Mixed
open Dispatch
variable {d n k : Nat} {b : Bool} {cat : Catalog d} {B : Receiver d}

private theorem methodActions_total {carrier : Nat} {D T : Family d}
    {as' : List D.Ctor} {ts : List T.Ctor}
    (marks : ∀ c ∈ as', (mark b carrier D c).isSome = true)
    (len : as'.length = ts.length) (env : Subst (d+D.arity) (d+n))
    (args : Args (d+n)) (S g f : Term (d+n)) :
    ∃ t, methodActions b carrier D T env args S g as' ts f = some t := by
  induction as' generalizing ts f with
  | nil =>
    cases ts with
    | nil => exact ⟨f,rfl⟩
    | cons => contradiction
  | cons a as' ih =>
    cases ts with
    | nil => contradiction
    | cons c ts =>
      obtain ⟨row,hrow⟩ := Option.isSome_iff_exists.mp (marks a (.head _))
      rw [methodActions, hrow]
      apply ih (fun x hx => marks x (.tail _ hx)) (Nat.succ.inj len)

private theorem finish {α β : Type} {x : Option α} {f : α → β}
    (h : ∃ a, x = some a) : ∃ b, (do let a ← x; return f a) = some b := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨f a,rfl⟩

private theorem layerAction_total {I : Intro d} (ok : receiverOK cat B = true)
    (hi : I ∈ B.intros) (L : Layer d k)
    (valid : layerOK cat B.key.level b B.level B.intros L = true)
    (need : Demand.mk L.target (L.source I.level) L.carrier ∈ demands B)
    (s : Subst (d+k) (d+n)) (S R g x : Term (d+n)) :
    ∃ t, layerAction b cat I.level L s S R g x = some t := by
  obtain ⟨_,_,resolved,_⟩ := demand_resolved ok need
  unfold resolveDemand at resolved
  obtain ⟨T,ht,rest⟩ := Option.bind_eq_some_iff.mp resolved
  obtain ⟨D,hd,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨r,hr,_⟩ := Option.bind_eq_some_iff.mp rest
  change resolve cat L.target = some T at ht
  change resolve cat (L.source I.level) = some D at hd
  rw [layerOK, ht] at valid
  have pair := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 I hi
  rw [hd] at pair
  change aligned b L.carrier D T I.level B.level = true at pair
  simp only [layerAction, hd, ht, hr, Option.bind_eq_bind, Option.bind_some]
  apply finish
  exact methodActions_total (aligned_marks pair).1 (aligned_length pair) _ _ _ _ _

private theorem action_total {I : Intro d} (ok : receiverOK cat B = true)
    (hi : I ∈ B.intros) (res : Result d b k)
    (valid : resultOK cat B.key.level B.level B.intros res = true)
    (need : ∀ a, res.demand I.level = some a → a ∈ demands B)
    (s : Subst (d+k) (d+n)) (S R g x : Term (d+n)) :
    ∃ t, action cat I.level res s S R g x = some t := by
  induction res generalizing n with
  | fixed | direct => exact ⟨_,rfl⟩
  | layer L => exact layerAction_total ok hi L valid (need _ rfl) s S R g x
  | request q a rest ih =>
    rw [action]
    apply finish
    exact ih (n := n+1) (Bool.and_eq_true_iff.mp valid).2 need _ _ _ _ _

theorem template_total (ok : receiverOK cat B = true)
    {m : Method d B.index.isSome (depth B.arity B.index.isSome)} (hm : m ∈ B.methods)
    {I : Intro d} (hi : I ∈ B.intros) : ∃ t, template cat B m.result I = some t := by
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 m hm
  unfold template
  apply action_total ok hi _ (Bool.and_eq_true_iff.mp valid).2
  intro a ha
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨I,hi,List.mem_filterMap.mpr ⟨m,hm,ha⟩⟩)

private theorem mapM_total {α β : Type} {xs : List α} {f : α → Option β}
    (ok : ∀ x ∈ xs, ∃ y, f x = some y) : ∃ ys, xs.mapM f = some ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := ok x (.head _)
    obtain ⟨ys,hys⟩ := ih (fun a ha => ok a (.tail _ ha))
    exact ⟨y :: ys, by rw [List.mapM_cons, hy, hys]; rfl⟩

private theorem compileBlock_total {ds : Library d} (ok : load ds = true)
    {b : Block d} (hb : b ∈ ds) : ∃ p, compileBlock (catalog ds) b = some p := by
  cases b with
  | data => exact ⟨_,rfl⟩
  | codata B =>
    have formed := (receiver_formed ok hb).1
    rw [compileBlock]
    apply mapM_total
    intro p hp
    unfold compileMethod
    apply finish
    apply mapM_total
    intro I hi
    obtain ⟨t,ht⟩ := template_total formed (List.fst_mem_of_mem_zipIdx hp) hi
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨t,ht,rfl⟩⟩

/-- Keep the full catalog fixed while compiling each suffix. Its first
receiver may need a layer allocated in an earlier block. -/
theorem compile_total {ds : Library d} (ok : load ds = true) :
    ∃ p, compile (catalog ds) ds = some p := by
  suffices ∀ xs : Library d, (∀ b ∈ xs, b ∈ ds) → ∃ p, compile (catalog ds) xs = some p from
    this ds (fun _ h => h)
  intro xs sub
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons b xs ih =>
    obtain ⟨rs,hr⟩ := compileBlock_total ok (sub b (.head _))
    obtain ⟨rest,ht⟩ := ih (fun a ha => sub a (.tail _ ha))
    exact ⟨rs ++ rest, by rw [compile, hr, ht]; rfl⟩

end Linea.Core.Mixed
