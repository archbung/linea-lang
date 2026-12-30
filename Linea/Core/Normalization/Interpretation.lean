import Linea.Core.Normalization.Dispatch
import Linea.Core.Normalization.Data
import Linea.Core.Normalization.Formation
import Linea.Core.Normalization.Parameters

/-! Build the atomic part of the computability argument. nodeUnique
justifies the interpretation used by model. -/
namespace Linea.Core.Reducibility.Computability

variable {d : Nat} {ds : Library d} {D E : Family d}

theorem family_eq (ok : ds.load = true) (hd : D ∈ ds) (he : E ∈ ds)
    (eq : D.key.level = E.key.level) : D = E :=
  Dispatch.owner ok hd he (i := D.key.level.val)
    (by rw [Dispatch.layout]; exact List.mem_append_left _ List.mem_cons_self)
    (by rw [Dispatch.layout, eq]; exact List.mem_append_left _ List.mem_cons_self)

-- List.pairwise_lt_range currently depends on Classical.choice.
private theorem range_order (n : Nat) : (List.range n).Pairwise (· < ·) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro i hi j hj
    rw [List.mem_singleton.mp hj]
    exact List.mem_range.mp hi

/-- Each family occupies a strictly increasing block of declaration levels. -/
theorem block_order (ok : ds.load = true) (hd : D ∈ ds) :
    (Dispatch.keys D).Pairwise (· < ·) := by
  have all : (ds.flatMap Dispatch.keys).Pairwise (· < ·) := by
    unfold Dispatch.keys
    rw [← List.map_flatMap]
    change (ds.entries.map (fun e => e.1.level.val)).Pairwise (· < ·)
    rw [(Library.layout ok).1]
    exact range_order d
  exact (List.pairwise_flatMap.mp all).1 D hd

theorem family_lt_ctor (ok : ds.load = true) (hd : D ∈ ds) {c : D.Ctor} (hc : c ∈ D.ctors) :
    D.key.level.val < c.key.level.val := by
  have h := block_order ok hd
  rw [Dispatch.layout, List.pairwise_append, List.pairwise_cons] at h
  exact h.1.1 _ (List.mem_map_of_mem hc)

theorem family_lt_rule (ok : ds.load = true) (hd : D ∈ ds) {r : Rule d} (hr : r ∈ D.rules) :
    D.key.level.val < r.key.level.val := by
  have h := block_order ok hd
  rw [Dispatch.layout, List.pairwise_append] at h
  exact h.2.2 _ List.mem_cons_self _ (List.mem_map_of_mem hr)

/-- Coverage in declaration level order, before translation to variable slots. -/
theorem covers_level (ok : ds.load = true) (j : Fin d) :
    ∃ (key : Key d) (U : Term d), (key,U) ∈ ds.entries ∧ key.level = j := by
  have m : j.val ∈ ds.entries.map (fun e => e.1.level.val) := by
    rw [(Library.layout ok).1]
    exact List.mem_range.mpr j.isLt
  obtain ⟨⟨key,U⟩,mem,h⟩ := List.mem_map.mp m
  exact ⟨key,U,mem,Fin.ext h⟩

end Linea.Core.Reducibility.Computability

namespace Linea.Core.Reducibility.Computability
open Dispatch Indexed

variable {d n m : Nat} {ds : Library d} {D : Family d} {x t : Term (d+n)}
  {s : Subst (d+D.arity) (d+n)} {i : Index d D.index.isSome n}

/-- Only ordinary fields request a smaller interpretation. Recursive children
are governed by the inductive definition of Data at the same parameters. -/
def AllFields (D : Family d) (s : Subst (d+D.arity) (d+n)) (I : Interp d) (R : Rel d) :=
  ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ c : D.Ctor, c ∈ D.ctors →
    Covers I R (fun l => (s l).rename r) c.fields

theorem AllFields.self {I : Interp d} {R : Rel d} (h : AllFields D s I R) :
    ∀ c : D.Ctor, c ∈ D.ctors → Covers I R s c.fields := by
  simpa only [Term.rename_id] using h id LocalRen.id

inductive Node (ds : Library d) (R : Rel d) : {n : Nat} → Term (d+n) → Pred (d+n) → Prop where
  | neutral {n : Nat} {t x : Term (d+n)} :
      Conv ds t x → Normal ds x → Safe ds x → Node ds R t (StronglyNormalizing ds)
  | data {n : Nat} {t : Term (d+n)} {D : Family d} {s : Subst (d+D.arity) (d+n)}
      {I : Interp d} {i : Index d D.index.isSome n} :
      D ∈ ds → Fixed s → Stable ds I → AllFields D s I R →
      Conv ds t (indexed (HeadAt D s) i) →
      Node ds R t (Data ds D I (HeadAt D s) i)

private theorem toArgs (hs : Fixed s) (i : Index d D.index.isSome n) :
    indexed (HeadAt D s) i = applyArgs (head D.key.level)
      (uniform .zero (D.params.values s) ++ suffix i) := by
  rw [HeadAt,D.head_sub _ hs,Dispatch.append]
  generalize D.index.isSome = b at i
  cases i <;> rfl

private theorem rigidHead (ok : ds.load = true) (hd : D ∈ ds)
    (hs : Fixed s) (e : Conv ds x (indexed (HeadAt D s) i)) :
    ∃ y ys, Steps ds x y ∧ y = applyArgs (head D.key.level) ys := by
  rw [toArgs hs] at e
  obtain ⟨y,l,r⟩ := e.join ok
  obtain ⟨ys,f,_⟩ := steps_spine (disjoint ok hd (.head _)) r
  exact ⟨_,_,l,f⟩

private theorem noMix (ok : ds.load = true) (hd : D ∈ ds)
    (hs : Fixed s) (e : Conv ds x (indexed (HeadAt D s) i))
    (nf : Normal ds x) (safe : Safe ds x) : False := by
  obtain ⟨y,ys,l,rfl⟩ := rigidHead ok hd hs e
  rw [nf.stop l] at safe
  obtain ⟨_,v,_⟩ := safe.view [] (view_args _ _ _)
  rw [disjoint ok hd (.head _)] at v
  contradiction

theorem nodeUnique (ok : ds.load = true) {P Q : Pred (d+n)} {R S : Rel d}
    (p : Node ds R t P) (q : Node ds S t Q)
    (agree : ∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv ds a b → U = V) :
    P = Q := by
  cases p with
  | neutral e nf safe =>
    cases q with
    | neutral => rfl
    | data hd hs _ _ g => exact (noMix ok hd hs (e.symm.trans g) nf safe).elim
  | @data D s I i hd hs si ci e =>
    cases q with
    | neutral g nf safe => exact (noMix ok hd hs (g.symm.trans e) nf safe).elim
    | @data E u J j he hu sj cj f =>
      have eq := e.symm.trans f
      rw [toArgs hs,toArgs hu] at eq
      have h := (Conv.apps_inj ok (disjoint ok hd (.head _)) (disjoint ok he (.head _)) eq).1
      cases family_eq ok hd he h
      exact dataUnique (R := R) (S := S) ok hd si sj hs hu ci.self cj.self agree (e.symm.trans f)

private def NotType {k} : Term k → Prop
  | .univ _ | .pi .. => False
  | _ => True

private theorem notSpine (j : Fin d) (ys : Args (d+n)) :
    NotType (applyArgs (head j) ys) := by
  generalize e : applyArgs (head j) ys = z
  have v := congrArg (fun x => view (d := d) x []) e
  rw [view_args] at v
  cases z <;> first | trivial | contradiction

private theorem notSafe (h : Safe ds x) : NotType x := by
  cases h with
  | full => exact notSpine _ _
  | _ => trivial

private theorem other (ok : ds.load = true) {P : Pred (d+n)} {R : Rel d}
    (h : Node ds R t P) (e : Conv ds x t) (nf : ∀ y, Steps ds x y → ¬ NotType y) : False := by
  cases h with
  | neutral g stop safe =>
    obtain ⟨_,p,q⟩ := (e.trans g).join ok
    cases stop.stop q
    exact nf _ p (notSafe safe)
  | data hd hs _ _ g =>
    obtain ⟨_,_,l,r⟩ := rigidHead ok hd hs (e.trans g)
    rw [r] at l
    exact nf _ l (notSpine _ _)

def model (ok : ds.load = true) : Atoms ds where
  load := ok
  atom := fun {_} t P R => Node ds R t P
  cand := by
    intro n t P R a
    cases a with
    | neutral => exact snCandidate
    | data hd => exact dataCandidate ok hd
  unique := fun p q h => nodeUnique ok p q h
  conv := by
    intro n t u P R h e
    cases h with
    | neutral g a b => exact .neutral (e.symm.trans g) a b
    | data hd hs si ci g => exact .data hd hs si ci (e.symm.trans g)
  move := by
    intro n m t P R r h p
    cases h with
    | neutral g a b =>
      refine ⟨_,.neutral (g.rename p.fixed) ?_ (b.rename p),fun _ z => p.sn z⟩
      intro y e
      obtain ⟨_,u,_⟩ := p.origin e
      exact a u
    | @data D s I i hd hs si ci g =>
      have e := g.rename p.fixed
      rw [renamed_indexed, HeadAt,Term.rename_subst] at e
      refine ⟨_,.data hd (fixedMove hs p) si ?_ e,?_⟩
      · intro k ρ q c hc
        simp only [Term.rename_rename]
        exact ci _ (compose p q) c hc
      · intro x hx
        have z := hx.move si p
        rw [HeadAt,Term.rename_subst] at z
        exact z
  apartU := by
    intro n i t P R h e
    apply other ok h e.symm
    intro y p
    rw [p.univ]
    exact id
  apartPi := by
    intro n q t a b P R h e
    apply other ok h e.symm
    intro y p
    obtain ⟨_,_,rfl,_⟩ := pathPi p
    exact id
  stuck := fun h v => ⟨_,.neutral (.refl _) v h⟩

end Linea.Core.Reducibility.Computability
