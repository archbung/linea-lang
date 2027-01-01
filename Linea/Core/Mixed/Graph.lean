import Linea.Core.Mixed.GraphObservation
import Linea.Core.Mixed.GraphPrefix

/-! Raw soundness for all compiled rules in one valuation. Selecting
a block by the first successful lookup lets us reuse data dispatch on
a singleton library without assuming that library loads in isolation. -/
namespace Linea.Core.Mixed.Graph
open Semantics Domain Operations
variable {d n : Nat} {ds : Library d} {codes : Val d} {e : Val (d+n)}
  {r : Code d} {a : Arm d} {xs ys : Dispatch.Args (d+n)}

private theorem first_block {cat : Catalog d} {p : Program d} {j : Fin d}
    (h : compile cat ds = some p) (hr : Mixed.lookup p j = some r) :
    ∃ b ∈ ds, ∃ rs, compileBlock cat b = some rs ∧ Mixed.lookup rs j = some r := by
  induction ds generalizing p with
  | nil =>
    rw [compile] at h
    cases h
    contradiction
  | cons b tail ih =>
    rw [compile] at h
    obtain ⟨first,hb,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨last,ht,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [Mixed.lookup,List.find?_append] at hr
    cases hf : Mixed.lookup first j with
    | some s =>
      unfold Mixed.lookup at hf
      rw [hf] at hr
      exact ⟨b,List.mem_cons_self,first,hb,hf.trans hr⟩
    | none =>
      unfold Mixed.lookup at hf
      rw [hf] at hr
      obtain ⟨u,hu,other⟩ := ih ht hr
      exact ⟨u,List.mem_cons_of_mem _ hu,other⟩

private theorem data_eq (ok : load ds = true) (pin : Pinned ds codes e)
    {s : Instance d} (hs : Block.data s ∈ ds)
    (hit : Match (program ds) r a xs ys) (hr : Mixed.lookup (s.family.rules.map dataCode) r.key = some r) :
    den (call r a xs ys) e = den (a.run xs ys) e := by
  have get : Mixed.lookup (dataProgram [s.family]) r.key = some r := by
    simpa only [dataProgram,List.flatMap_cons,List.flatMap_nil,List.append_nil] using hr
  rw [lookup_dataProgram] at get
  obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp get
  have pick := hit.ctor
  rw [select_dataCode] at pick
  obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp pick
  have mt : Dispatch.Match [s.family] u c xs ys := ⟨hu,hc,hit.methods,hit.fields⟩
  have mem : s ∈ catalog ds := List.mem_filterMap.mpr ⟨_,hs,rfl⟩
  obtain ⟨ctors,elims⟩ := pin.data ok s mem
  have hrule : u ∈ s.family.rules := by
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using
      List.mem_of_find?_eq_some hu
  have owner := s.family.owns hrule
  have ctorEq : ∀ c ∈ u.owner.ctors, e (Slot.decl c.key.level) = ctor u.owner c := by
    rw [owner]
    exact ctors
  rw [run_dataArm u c _ _ mt.methods mt.fields]
  exact Operations.matched mt (elims _ hrule) (ctorEq c (List.mem_of_find?_eq_some hc))

private theorem codata_eq (ok : load ds = true) (pin : Pinned ds codes e)
    {B : Receiver d} (hb : Block.codata B ∈ ds) (hit : Match (program ds) r a xs ys)
    {rs : Program d} (gen : compileBlock (catalog ds) (.codata B) = some rs)
    (hr : Mixed.lookup rs r.key = some r) :
    den (call r a xs ys) e = den (a.run xs ys) e := by
  rw [compileBlock] at gen
  have mapped := mapM_keys (compileMethod (catalog ds) B) some (fun _ _ eq => eq.symm) gen
  have mem := List.mem_map_of_mem (f := some) (List.mem_of_find?_eq_some hr)
  rw [mapped] at mem
  obtain ⟨m,hm,compiled⟩ := List.mem_map.mp mem
  obtain ⟨u,cu,_,key,grade,grades,_⟩ := lookup_method ok hb hm
  have same : r = u := Option.some.inj (compiled.symm.trans cu)
  subst u
  have hx := hit.methods.trans grades
  rcases observe_method compiled hit with ⟨rfl,_⟩ | ⟨i,t,hi,ht,rfl,_⟩
  · rw [call,key,grade,run_rollArm B _ _ _ hx hit.fields]
    exact observe_roll ok pin hb hm hx hit.fields
  · rw [call,key,grade,run_introArm B _ _ _ _ _ hx hit.fields]
    exact observe_intro ok pin hb hm hi hx hit.fields ht

theorem root (ok : load ds = true) (pin : Pinned ds codes e)
    {t u : Term (d+n)} (h : Mixed.step (program ds) t = some u) :
    den t e = den u e := by
  obtain ⟨r,a,xs,ys,hit,rfl,rfl⟩ := parts h
  obtain ⟨b,hb,rs,gen,hr⟩ := first_block (generated ok) hit.elim
  cases b with
  | data s =>
    rw [compileBlock] at gen
    cases gen
    exact data_eq ok pin hb hit hr
  | codata B => exact codata_eq ok pin hb hit gen hr

theorem Pinned.push (pin : Pinned ds codes e) (x : D) :
    Pinned (n := n+1) ds codes (Domain.push e x) := by
  intro i
  rw [Slot.decl_succ]
  exact pin i

theorem step (ok : load ds = true) (pin : Pinned ds codes e)
    {t u : Term (d+n)} (h : Step (program ds) t u) : den t e = den u e := by
  induction h with
  | root h => exact root ok pin h
  | beta => rw [den,den,discharge,lamBeta]
  | piL _ ih | appL _ ih | appR _ ih => rw [den,den,ih pin]
  | lamL => rfl
  | piR _ ih | lamR _ ih =>
    rw [den,den]
    try apply congrArg (node .pi _)
    apply congrArg lam
    funext x
    exact ih (pin.push x)

theorem conversion (ok : load ds = true) (pin : Pinned ds codes e)
    {t u : Term (d+n)} (h : Conv (program ds) t u) : den t e = den u e := by
  induction h with
  | refl => rfl
  | red h => exact step ok pin h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem all_locals (ok : load ds = true) {t u : Term (d+n)}
    (h : Conv (program ds) t u) (codes : Val d) (locals : Val n) :
    den t (Slot.split locals (globals ds codes)) = den u (Slot.split locals (globals ds codes)) :=
  conversion ok (codes := codes) (fun i => Slot.split_decl _ _ i) h

end Linea.Core.Mixed.Graph
