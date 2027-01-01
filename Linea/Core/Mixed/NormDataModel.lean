import Linea.Core.Mixed.NormDataHeads
import Linea.Core.Mixed.NormCoverCuts
import Linea.Core.Mixed.NormFormationParams

/-! Atomic interpretations of a mixed table. A receiver node requests
only the ordinary types needed to compare observations. The recursive
tests already live in the finite approximants of its predicate. -/
namespace Linea.Core.Mixed.Marked
open Dispatch Indexed

variable {d n m : Nat} {ds : Library d} {D : Family d} {x t : Term (d+n)}
  {s : Subst (d+D.arity) (d+n)}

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
      Conv (program ds) t x → Normal (program ds) x → Safe (program ds) x → Node ds R t (StronglyNormalizing (program ds))
  | data {n : Nat} {t : Term (d+n)} {D : Family d} {s : Subst (d+D.arity) (d+n)}
      {I : Interp d} {i : Index d D.index.isSome n} :
      Declared ds D → Fixed s → Stable ds I → AllFields D s I R →
      Conv (program ds) t (indexed (HeadAt D s) i) →
      Node ds R t (Data ds D I (HeadAt D s) i)
  | recv {n : Nat} {t : Term (d+n)} {B : Receiver d} {p : Subst (d+B.arity) (d+n)}
      {M : Ordinary (program ds)} {I : Indices d n} {i : Option (Term (d+n))} :
      Block.codata B ∈ ds → Fixed p → AllMethods M B p I R → I id i →
      Conv (program ds) t (atIndex (B.head.subst p) i) →
      Node ds R t (receiver M B p id i)

private def NotType {k} : Term k → Prop
  | .univ _ | .pi .. => False
  | _ => True

private theorem notSpine (j : Fin d) (ys : Args (d+n)) :
    NotType (applyArgs (head j) ys) := by
  generalize e : applyArgs (head j) ys = z
  have v := congrArg (fun x => view (d := d) x []) e
  rw [view_args] at v
  cases z <;> first | trivial | contradiction

private theorem notSafe (h : Safe (program ds) x) : NotType x := by
  cases h with
  | full => exact notSpine _ _
  | _ => trivial

private theorem other (ok : load ds = true) {P : Pred (d+n)} {R : Rel d}
    (h : Node ds R t P) (e : Conv (program ds) x t)
    (nf : ∀ y, Steps (program ds) x y → ¬ NotType y) : False := by
  cases h with
  | neutral g stop safe =>
    obtain ⟨_,p,q⟩ := (e.trans g).join (disjoint ok)
    cases stop.stop q
    exact nf _ p (notSafe safe)
  | data hd hs _ _ g =>
    rw [dataArgs hs] at g
    obtain ⟨_,l⟩ := rigidHead ok (hd.family ok) (e.trans g)
    exact nf _ l (notSpine _ _)
  | recv hb hp _ _ g =>
    rw [receiverArgs hp] at g
    obtain ⟨_,l⟩ := rigidHead ok (receiver_rigid ok hb) (e.trans g)
    exact nf _ l (notSpine _ _)

private theorem atIndexRename (r : Ren (d+n) (d+m)) (A : Term (d+n)) (i : Option (Term (d+n))) :
    (atIndex A i).rename r = atIndex (A.rename r) (i.map (Term.rename r)) := by
  cases i <;> rfl

private theorem nodeMove {P : Pred (d+n)} {R : Rel d} {r : Ren (d+n) (d+m)}
    (h : Node ds R t P) (p : LocalRen r) :
    ∃ Q, Node ds R (t.rename r) Q ∧ ∀ x, P x → Q (x.rename r) := by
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
  | @recv B s M I i hb hs ci hi g =>
    have e := g.rename p.fixed
    rw [atIndexRename,Term.rename_subst] at e
    exact ⟨_,.recv hb (fixedMove hs p) (ci.move p)
      (ci.rename id r LocalRen.id p i hi) e,fun _ h => receiver_rename p h⟩

/-- Rigid heads determine the block and convert its erased arguments.
A receiver comparison uses only the ordinary requests covered by the
two nodes, with the recovered indices on their respective sides. -/
theorem nodeUnique (ok : load ds = true) {P Q : Pred (d+n)} {R S : Rel d}
    (p : Node ds R t P) (q : Node ds S t Q)
    (agree : ∀ {m} {a b : Term (d+m)} {U V}, R a U → S b V → Conv (program ds) a b → U = V) :
    P = Q := by
  cases p with
  | neutral e nf safe =>
    cases q with
    | neutral => rfl
    | data hd hs _ _ g =>
      rw [dataArgs hs] at g
      exact (noMix ok (hd.family ok) (e.symm.trans g) nf safe).elim
    | recv hb hp _ _ g =>
      rw [receiverArgs hp] at g
      exact (noMix ok (receiver_rigid ok hb) (e.symm.trans g) nf safe).elim
  | @data D s I i hd hs si ci e =>
    cases q with
    | neutral g nf safe =>
      rw [dataArgs hs] at e
      exact (noMix ok (hd.family ok) (g.symm.trans e) nf safe).elim
    | @data E u J j he hu sj cj f =>
      have eq := e.symm.trans f
      rw [dataArgs hs,dataArgs hu] at eq
      have h := (Conv.apps_inj (disjoint ok) (hd.family ok) (he.family ok) eq).1
      cases family_eq ok hd he h
      exact dataUnique (R := R) (S := S) ok hd si sj hs hu ci.self cj.self agree (e.symm.trans f)
    | recv hb hp _ _ f =>
      rw [dataArgs hs] at e
      rw [receiverArgs hp] at f
      have h := Conv.apps_inj (disjoint ok) (hd.family ok) (receiver_rigid ok hb) (e.symm.trans f)
      exact (family_ne_receiver ok hd hb h.1).elim
  | @recv B s M I i hb hs ci hi e =>
    rw [receiverArgs hs] at e
    cases q with
    | neutral g nf safe =>
      exact (noMix ok (receiver_rigid ok hb) (g.symm.trans e) nf safe).elim
    | data hd hu _ _ f =>
      rw [dataArgs hu] at f
      have h := Conv.apps_inj (disjoint ok) (hd.family ok) (receiver_rigid ok hb) (f.symm.trans e)
      exact (family_ne_receiver ok hd hb h.1).elim
    | @recv C u N J j hc hu cj hj f =>
      rw [receiverArgs hu] at f
      obtain ⟨same,args⟩ := Conv.apps_inj (disjoint ok) (receiver_rigid ok hb)
        (receiver_rigid ok hc) (e.symm.trans f)
      cases receiver_eq ok hb hc same
      obtain ⟨params,indices⟩ := Parameters.inject B.params hs hu args
      exact receiverUnique ci cj agree params hi hj (indexArgsConv indices)

def model (ok : load ds = true) : Atoms ds where
  load := ok
  atom := fun {_} t P R => Node ds R t P
  cand := by
    intro n t P R a
    cases a with
    | neutral => exact snCandidate
    | data hd => exact dataCandidate ok hd
    | recv => exact receiver_cand ok
  unique := fun p q h => nodeUnique ok p q h
  conv := by
    intro n t u P R h e
    cases h with
    | neutral g a b => exact .neutral (e.symm.trans g) a b
    | data hd hs si ci g => exact .data hd hs si ci (e.symm.trans g)
    | recv hb hp ci hi g => exact .recv hb hp ci hi (e.symm.trans g)
  move := fun h p => nodeMove h p
  apartU := by
    intro n i t P R h e
    apply other ok h e.symm
    intro y p
    have nf : Normal (program ds) (n := n) (.univ i) := by
      intro z step
      cases step with | root hit => contradiction
    rw [← nf.stop p]
    exact id
  apartPi := by
    intro n q t a b P R h e
    apply other ok h e.symm
    intro y p
    obtain ⟨_,_,rfl,_⟩ := pathPi p
    exact id
  stuck := fun h v => ⟨_,.neutral (.refl _) v h⟩

end Linea.Core.Mixed.Marked
