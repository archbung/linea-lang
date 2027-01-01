import Linea.Core.Mixed.NormFormationReads

/-! familyComp and ctorComp turn the family interpretation into
computability of the generated family and constructor slots. -/
namespace Linea.Core.Mixed.Marked
open Indexed Dispatch
variable {d : Nat} {ds : Library d}

/-- Computability of a generated family slot from its type interpretation
and a code at the declared universe for each saturated application. -/
theorem familyComp (M : Atoms ds) {D : Family d} (hd : Declared ds D)
    (code : ∀ {n} (s : Subst (d+D.arity) (d+n)), Fixed s → ParamComp M D.params s →
      ∀ i : Index d D.index.isSome n, ∃ P,
        G M (· < D.universeLevel) (indexed (HeadAt D s) i) P)
    (g : ∃ P, Top M (n := 0) D.familyType P) :
    Comp M (n := 0) D.key.term D.familyType := by
  have short (k : Nat) : Short (program ds) D.key.level k := by
    intro E he
    rw [hd.family M.load] at he
    contradiction
  unfold Family.familyType at g ⊢
  refine introParams M D.params _ D.key g (fun j _ => short j) ?_
  intro n s hs hp top
  have pf := hp.prefix D.key (short _)
  generalize D.index = ix at code top ⊢
  cases ix with
  | none =>
    obtain ⟨_,h⟩ := code s hs hp .none
    rw [indexed,HeadAt,D.head_sub _ hs] at h
    exact enter pf.sn h
  | some a =>
    refine introAction top pf.sn ?_
    intro m r u x hx _
    have hsr := fixedMove hs u
    have hpr := hp.move u
    obtain ⟨_,h⟩ := code _ hsr hpr (.atTerm x)
    rw [indexed,HeadAt,D.head_sub _ hsr] at h
    rw [manyMove,valuesMove,Key.term,Term.rename,u.fixed]
    exact enter ((hpr.prefix D.key (short _)).arg (short _) .zero hx.sn).sn h

variable {n m k : Nat} {b : Bool} {M : Atoms ds}
  {xs ys : Args (d+n)} {j : Fin d} {t : Term (d+n)}

private theorem pathSpine (rigid : lookup (program ds) j = none)
    (path : Steps (program ds) (applyArgs (head j) xs) t) :
    ∃ ys, t = applyArgs (head j) ys ∧ ArgsRel (Steps (program ds)) xs ys := by
  induction path with
  | nil =>
    refine ⟨xs,rfl,?_⟩
    induction xs with
    | nil => exact .nil
    | cons p _ ih => cases p; exact .cons .nil ih
  | snoc prev step ih =>
    obtain ⟨vs,rfl,h⟩ := ih
    obtain ⟨ws,rfl,k⟩ := (step_par step).spine_inv (by
      intro zs _ u hit
      obtain ⟨_,e,_⟩ := step_head hit
      rw [rigid] at e
      contradiction)
    refine ⟨ws,rfl,?_⟩
    clear step prev
    induction h generalizing ws with
    | nil => cases k; exact .nil
    | cons p _ ih =>
      cases k with
      | cons q qs => exact .cons (p.trans q.steps) (ih _ qs)

private theorem fieldsPath (p : Parameters d k) {s s' : Subst (d+k) (d+n)}
    (h : ArgsRel (Steps (program ds)) (uniform .zero (p.values s) ++ xs)
      (uniform .zero (p.values s') ++ ys)) :
    (∀ i : Fin k, Steps (program ds) (s (Slot.loc i)) (s' (Slot.loc i))) ∧ ArgsRel (Steps (program ds)) xs ys := by
  induction p generalizing xs ys with
  | nil => exact ⟨fun i => Fin.elim0 i,h⟩
  | snoc p a ih =>
    simp only [Parameters.values,uniform,List.map_append,List.map_singleton,List.append_assoc,
      List.cons_append,List.nil_append] at h
    obtain ⟨terms,args⟩ := ih h
    cases args with
    | cons path tail =>
      refine ⟨?_,tail⟩
      intro i
      cases i using Fin.cases
      · exact path
      · exact terms _

private theorem convPath (h : ArgsRel (Steps (program ds)) xs ys) :
    ArgsRel (Conv (program ds)) xs ys := by
  induction h with
  | nil => exact .nil
  | cons p _ ih => exact .cons p.conv ih

private theorem descend {x y A B : Term (d+n)} (c : Comp M x A) (e : Steps (program ds) x y)
    (u : Conv (program ds) A B) : Comp M y B := by
  obtain ⟨P,g,c⟩ := c
  exact ⟨P,G.conv g u,(G.cand g).down c e⟩

private theorem inspectFields {F F' Y : Term (d+n)}
    {s s' : Subst (d+k) (d+n)} {fs : Fields d b k}
    (h : Payload ds (Application.interpret M) F Y s fs xs)
    (hf : Conv (program ds) F F') (hs : Related ds s s') (path : ArgsRel (Steps (program ds)) xs ys) :
    Plain ds (Application.interpret M) F' Y s' fs ys ∧
    ∀ i x, Child i x s' fs ys → Comp M x (indexed F i) := by
  induction fs generalizing xs ys with
  | result i =>
    cases path with
    | nil =>
      rw [Payload] at h
      rw [Plain]
      exact ⟨(hs.index i hf).symm.trans h,fun _ _ z => by contradiction⟩
    | cons => contradiction
  | field q a fs ih =>
    cases path with
    | nil => contradiction
    | cons p ps =>
      rw [Payload] at h
      obtain ⟨rest,children⟩ := ih h.2 (hs.push p.conv) ps
      rw [Plain]
      exact ⟨⟨descend h.1 p (hs.sub a),rest⟩,fun i x z => children i x (by rw [Child] at z; exact z)⟩
  | child q j fs ih =>
    cases path with
    | nil => contradiction
    | cons p ps =>
      rw [Payload] at h
      obtain ⟨rest,children⟩ := ih h.2 (hs.push p.conv) ps
      rw [Plain]
      refine ⟨rest,?_⟩
      intro i x z
      rw [Child] at z
      rcases z with ⟨rfl,rfl⟩ | z
      · rw [Index.eval_eq]
        exact descend h.1 p (hs.index j (.refl _))
      · exact children _ _ z

private theorem getFields {D : Family d} (hd : Declared ds D) {c : D.Ctor} (hc : c ∈ D.ctors)
    {s : Subst (d+D.arity) (d+n)} (fix : Fixed s) (p : ParamComp M D.params s) {Y : Term (d+n)}
    (h : Payload ds (Application.interpret M) (HeadAt D s) Y s c.fields xs)
    (a : D.Ctor) (ys : Args (d+n)) (pickedA : pick D a.key.level = some a)
    (grades : ys.map Prod.fst = ctorGrades D a)
    (path : Steps (program ds) (applyArgs (many .zero c.key.term (D.params.values s)) xs)
      (applyArgs (head a.key.level) ys)) :
    ParamComp M D.params (CEnv D ys) ∧
    Plain ds (Application.interpret M) (HeadAt D (CEnv D ys)) Y (CEnv D ys) a.fields (Tail D ys) ∧
    ∀ i x, Child i x (CEnv D ys) a.fields (Tail D ys) → Comp M x (indexed (HeadAt D s) i) := by
  have fix' : Fixed (CEnv D ys) := Subst.preserves_ofLocals _ _
  rw [(ctorView grades).2,D.head_sub _ fix',many,many,← Dispatch.append,← Dispatch.append] at path
  obtain ⟨_,eq,rel⟩ := pathSpine (hd.ctor M.load hc) path
  obtain ⟨same,e⟩ := head_inj eq
  rw [same, hd.pick M.load hc] at pickedA
  obtain rfl := Option.some.inj pickedA
  rw [← e] at rel
  have ps := (Parameters.inject D.params fix fix' (convPath rel)).1
  obtain ⟨terms,fields⟩ := fieldsPath D.params rel
  exact ⟨fun i => descend (p i) (terms i) (ps.sub _),inspectFields h (ps.sub _) ps fields⟩

private theorem goodSN {s : Subst (d+k) (d+n)} {a : Option (Term (d+k))}
    {i : Index d a.isSome n} (h : GoodAt M s a i) : IndexSN ds i := by
  cases a with
  | none => cases i; trivial
  | some a => cases i; rw [GoodAt] at h; exact h.sn

private theorem fullCtor {D : Family d} (hd : Declared ds D) {c : D.Ctor} (hc : c ∈ D.ctors)
    (readD : Reads M D) (indices : DataIndices M D) {s : Subst (d+D.arity) (d+n)}
    (fix : Fixed s) (p : ParamComp M D.params s) {i : Index d D.index.isSome n}
    (sn : StronglyNormalizing (program ds) (applyArgs (many .zero c.key.term (D.params.values s)) xs))
    (h : Payload ds (Application.interpret M) (HeadAt D s) (indexed (HeadAt D s) i) s c.fields xs) :
    Comp M (applyArgs (many .zero c.key.term (D.params.values s)) xs) (indexed (HeadAt D s) i) := by
  refine (readD _ fix p i _).mpr (.intro sn ?_ ?_ ?_)
  · intro a ys pa grades path
    exact (getFields hd hc fix p h a ys pa grades path).2.1
  · intro a ys pa grades path j x hx
    obtain ⟨params,plain,_⟩ := getFields hd hc fix p h a ys pa grades path
    exact goodSN (indices _ (Subst.preserves_ofLocals _ _) params a
      (List.mem_of_find?_eq_some pa) plain j x hx)
  · intro a ys pa grades path j x hx
    exact (readD _ fix p j x).mp ((getFields hd hc fix p h a ys pa grades path).2.2 j x hx)

private theorem extendSpine {l : Nat} (rigid : lookup (program ds) j = none)
    (pre : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → Prefix (program ds) j l (t.rename r))
    {f : Term (d+k)} {s : Subst (d+k) (d+n)} {fs : Fields d b k}
    (g : ∃ P, Top M ((fs.ctor f).subst s) P)
    (run : ∀ {m} (r : Ren (d+n) (d+m)), LocalRen r → ∀ (i : Index d b m) xs,
      StronglyNormalizing (program ds) (applyArgs (t.rename r) xs) →
      Payload ds (Application.interpret M) ((f.subst s).rename r)
        (indexed ((f.subst s).rename r) i) (fun j => (s j).rename r) fs xs →
      Comp M (applyArgs (t.rename r) xs) (indexed ((f.subst s).rename r) i)) :
    Comp M t ((fs.ctor f).subst s) := by
  induction fs generalizing n l with
  | result i =>
    rw [Fields.ctor,Index.opened]
    have r := run id LocalRen.id (i.eval s) [] (pre id LocalRen.id).sn
    simp only [Term.rename_id,Payload,Index.eval_eq] at r
    exact r (.refl _)
  | field q a fs ih | child q a fs ih =>
    rw [Fields.ctor,Term.subst] at g ⊢
    refine introAction g (by simpa only [Term.rename_id] using (pre id LocalRen.id).sn) ?_
    intro m r hr x hx gx
    rw [Term.rename_subst,← Subst.lift_rename,Term.open_sub] at gx ⊢
    refine ih (l := l+1) ?_ gx ?_
    · intro z u hu
      rw [Term.rename,Term.rename_rename]
      exact (pre _ (compose hr hu)).arg (by intro D e; rw [rigid] at e; contradiction)
        q (hu.sn hx.sn)
    · intro z u hu i xs sn pay
      have old := hx.move hu
      have e : f.weaken.subst (Slot.cons x (fun i => (s i).rename r)) = (f.subst s).rename r := by
        rw [Term.weaken,Term.subst_rename,Term.rename_subst]
        rfl
      rw [e,Term.rename_rename] at pay ⊢
      rw [Term.rename,Term.rename_rename] at sn ⊢
      apply run _ (compose hr hu) i ((q,x.rename u)::xs) sn
      rw [Payload]
      rw [Term.rename_rename,Term.rename_subst] at old
      refine ⟨by first | exact old | rw [Index.opened] at old; rw [Term.rename_subst]; exact old,?_⟩
      have eq : (fun j => ((Slot.cons x (fun i => (s i).rename r)) j).rename u) =
          Slot.cons (x.rename u) (fun i => (s i).rename (fun i => u (r i))) := by
        funext i
        cases i using Fin.cases
        · rfl
        · exact Term.rename_rename ..
      rw [← eq]
      exact pay

/-- Introduce a constructor after its uniform parameters. The family
interpretation reads recursive children at their own evaluated indices. -/
theorem ctorComp (M : Atoms ds) {D : Family d} (hd : Declared ds D) {c : D.Ctor}
    (hc : c ∈ D.ctors) (readD : Reads M D) (indices : DataIndices M D) {n}
    (s : Subst (d+D.arity) (d+n)) (fix : Fixed s) (p : ParamComp M D.params s)
    (g : ∃ P, Top M ((D.constructorBody c).subst s) P) :
    Comp M (many .zero c.key.term (D.params.values s)) ((D.constructorBody c).subst s) := by
  have rigid := hd.ctor M.load hc
  unfold Family.constructorBody at g ⊢
  refine extendSpine (l := D.arity) rigid ?_ g ?_
  · intro m r hr
    rw [manyMove,valuesMove,Key.term,Term.rename,hr.fixed]
    exact (p.move hr).prefix c.key (by intro u e; rw [rigid] at e; contradiction)
  · intro m r hr i xs sn h
    rw [manyMove,valuesMove,Key.term,Term.rename,hr.fixed] at sn ⊢
    rw [Term.rename_subst] at h ⊢
    exact fullCtor hd hc readD indices (fixedMove fix hr) (p.move hr) sn h

end Linea.Core.Mixed.Marked
