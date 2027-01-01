import Linea.Core.Mixed.Real
import Linea.Core.Mixed.TotalEvaluation

/-! Open valuations transport along typed substitutions. The data theorems
recover all fields and indices at those same valuations. `normalAgreement`
compares this semantic observation with each closed normalization path. -/
namespace Linea.Core.Mixed.Real
open Semantics Operations GraphBase GraphCode GraphBuild
open Domain (D Val H app atom push R)
open Marked (Declared)
variable {d n m : Nat} {ds : Library d} {l : Locals d n} {k : Locals d m}
  {t a : Term (d+n)} {e : Val (d+n)}

theorem Local.pin (r : Local ds l e) : Graph.Pinned ds (codes ds) e := by
  induction r with
  | empty => exact pinned
  | push _ _ ih => exact ih.push _

theorem Local.fromReal (p : Graph.Pinned ds (codes ds) e)
    (r : Operations.Real (l.context (signature ds)) e) : Local ds l e := by
  induction l with
  | empty =>
    have eq : e = Real.vals ds := by
      funext i
      cases i using Slot.cases (d := d) (n := 0) with
      | l j => exact Fin.elim0 j
      | g j => exact (p j).trans (pinned j).symm
    rw [eq]
    exact .empty
  | @push n l a ih =>
    let u : Val (d+n) := fun i => e i.succ
    have eq : e = Domain.push u (e 0) := by funext i; cases i using Fin.cases <;> rfl
    have pin : Graph.Pinned ds (codes ds) u := by
      intro j
      have h := p j
      rw [Slot.decl_succ] at h
      exact h
    have tail : Operations.Real (l.context (signature ds)) u := by
      intro i
      have h := r i.succ
      rw [Locals.context, Context.push, Slot.cons_succ, Term.weaken, Operations.rename] at h
      exact h
    have h := r 0
    rw [Locals.context, Context.push, Slot.cons_zero, Term.weaken, Operations.rename] at h
    rw [eq]
    exact .push (ih pin tail) h

theorem regular (ok : admit ds = true) (valid : Checker.Valid ds l)
    (h : Checker.Typing ds l t a) (r : Local ds l e) :
    ∃ j, H (den a e) (atom (.u j)) := by
  obtain ⟨j,k⟩ := h.regular (Ready.ofValid valid (loaded ok)).valid
  exact ⟨j,sound ok k r⟩

theorem raw (ok : admit ds = true) (h : Conv (program ds) t a) (locals : Val n) :
    den t (Slot.split locals (Graph.globals ds (codes ds))) =
    den a (Slot.split locals (Graph.globals ds (codes ds))) :=
  Graph.all_locals (loaded ok) h _ _

theorem convert (ok : admit ds = true) (h : Conv (program ds) t a) (r : Local ds l e) :
    den t e = den a e :=
  Graph.conversion (loaded ok) r.pin h

theorem images (ok : admit ds = true) {s : Subst (d+n) (d+m)}
    (fix : Fixed s) (im : Images ds (l.context (signature ds)) (k.context (signature ds)) s)
    {u : Val (d+m)} (r : Local ds k u) :
    Local ds l (fun j => den (s j) u) ∧
    ∀ x : Term (d+n), den (x.subst s) u = den x (fun j => den (s j) u) := by
  obtain ⟨pin,all⟩ := realImages (loaded ok) r.pin (r.realized ok).2 fix im
  exact ⟨.fromReal pin all,fun x => Operations.subst x s u⟩

theorem substituted (ok : admit ds = true) {s : Subst (d+n) (d+m)}
    (fix : Fixed s) (im : Images ds (l.context (signature ds)) (k.context (signature ds)) s)
    {u : Val (d+m)} (r : Local ds k u) (h : Checker.Typing ds l t a) :
    H (den (t.subst s) u) (den (a.subst s) u) := by
  obtain ⟨v,eq⟩ := images ok fix im r
  rw [eq,eq]
  exact sound ok h v

/-- A dependent open telescope with an actual type and an element. -/
theorem actual (ds : Library d) :
    Checker.Valid ds (.push (.push .empty (.univ 0)) (.var 0)) ∧
    Local ds (.push (.push .empty (.univ 0)) (.var 0))
      (push (push (Real.vals ds) (atom .bit)) (atom (.lit true))) :=
  ⟨⟨⟨trivial,1,.univ⟩,0,.var⟩,
    .push (.push .empty (Domain.enter (.bit rfl))) (Domain.bitH.mpr ⟨true,rfl⟩)⟩

variable {F : Family d}

theorem family (ok : admit ds = true) (m : Declared ds F) :
    Real.vals ds (Slot.decl (n := 0) F.key.level) = interp F (Real.vals ds) := by
  obtain ⟨a,ha,rfl⟩ := m
  exact dataCodes ok a (List.mem_filterMap.mpr ⟨_,ha,rfl⟩)

theorem constructor (ok : load ds = true) (m : Declared ds F) {c : F.Ctor} (h : c ∈ F.ctors) :
    Real.vals ds (Slot.decl (n := 0) c.key.level) = ctor F c := by
  obtain ⟨a,ha,rfl⟩ := m
  exact (pinned.data ok a (List.mem_filterMap.mpr ⟨_,ha,rfl⟩)).1 c h

theorem position (ok : load ds = true) (m : Declared ds F)
    (c : F.Ctor) (j : Nat) (h : F.ctors[j]? = some c) : pos F c = j := by
  obtain ⟨a,ha,rfl⟩ := m
  exact positions ok (a := a) (List.mem_filterMap.mpr ⟨_,ha,rfl⟩) c j h

theorem head (ok : admit ds = true) (m : Declared ds F)
    {v : Val (d+F.arity)} (fit : Fits (Real.vals ds) F.params v) :
    den (F.head F.key) v = fork F.ctors v := by
  rw [GraphBuild.headDen fit, family ok m, evaluated GraphCode.laws F fit]

theorem smallData (ok : admit ds = true) (m : Declared ds F)
    {v : Val (d+F.arity)} (fit : Fits (Real.vals ds) F.params v) :
    Small F.universeLevel F.ctors v := by
  obtain ⟨a,ha,rfl⟩ := m
  exact small ok (a := a) (List.mem_filterMap.mpr ⟨_,ha,rfl⟩) (fun j _ => real ok j) fit

theorem familyEntry (m : Declared ds F) : (F.key, F.familyType) ∈ Mixed.entries ds := by
  obtain ⟨a,ha,rfl⟩ := m
  exact List.mem_flatMap.mpr ⟨_,ha,by simp [Block.entries, Family.entries]⟩

end Linea.Core.Mixed.Real

namespace Linea.Core.Mixed.Real
open Semantics
open Marked (Declared)
open Operations GraphBase GraphCode GraphBuild
open Linea.Core.Dispatch (many indexed)
open Domain (D Val H app atom push)

variable {d n k : Nat} {ds : Library d} {l : Locals d n} {e : Val (d+n)}
    {Γ : Context (d+n)} {s : Subst (d+k) (d+n)} {p : Parameters d k}

/-- Recover semantic parameter membership from any typing of the
parameter-saturated head. This uses the actual lookup, including open
dependent parameter arguments. -/
theorem parametersFit (ok : admit ds = true) (valid : Checker.Valid ds l)
    (r : Local ds l e) {key : Key d} {a : Term (d+k)}
    (fix : Fixed s) (row : (key, p.bind a) ∈ Mixed.entries ds)
    (h : Has ds (l.context (signature ds)) (many .zero key.term (p.values s))) :
    Fits (Real.vals ds) p (fun j => den (s j) e) := by
  induction p with
  | nil =>
    have eq : (fun j => den (s j) e) = Real.vals ds := by
      funext i
      cases i using Slot.cases (d := d) (n := 0) with
      | l j => exact Fin.elim0 j
      | g j =>
        rw [fix j,den]
        exact (r.pin j).trans (pinned j).symm
    rw [eq]
    exact .nil
  | @snoc k p t ih =>
    simp only [Parameters.values,many,Dispatch.uniform,List.map_append,Dispatch.append] at h
    let u : Subst (d+k) (d+n) := fun i => s i.succ
    have q : Fixed u := by
      intro j
      unfold u
      rw [← Slot.decl_succ]
      exact fix j
    have w := Ready.ofValid valid (loaded ok)
    have pr := Parameters.principal w p (A := .pi .zero t a) q row (Has.fn h)
    rw [Term.subst] at pr
    have val := sound ok (pr.advance w h).1 r
    rw [Operations.subst] at val
    have eq : (fun j => den (s j) e) = push (fun j => den (u j) e) (den (s 0) e) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [eq]
    exact .snoc (ih (a := .pi .zero t a) q row (Has.fn h)) val

variable {F : Family d} {sub : Subst (d+F.arity) (d+n)}
    {ix : Index d F.index.isSome n} {x : Term (d+n)}

theorem interpreted (ok : admit ds = true) (m : Declared ds F)
    (valid : Checker.Valid ds l) (r : Local ds l e)
    (fix : Fixed sub)
    (typed : Checker.Typing ds l x (indexed ((F.head F.key).subst sub) ix)) :
    let v := fun j => den (sub j) e
    Fits (Real.vals ds) F.params v ∧
    den (indexed ((F.head F.key).subst sub) ix) e = code F.ctors v (index ix e) := by
  obtain ⟨_,ha⟩ := typed.regular (Ready.ofValid valid (loaded ok)).valid
  have h : Has ds (l.context (signature ds)) (indexed ((F.head F.key).subst sub) ix) := ⟨_,ha⟩
  have applied := h.index
  rw [F.head_sub _ fix] at applied
  have mem : (F.key, F.familyType) ∈ Mixed.entries ds :=
    familyEntry m
  unfold Family.familyType at mem
  have fit := parametersFit ok valid r fix mem applied
  refine ⟨fit,?_⟩
  have eq : den ((F.head F.key).subst sub) e = fork F.ctors (fun j => den (sub j) e) := by
    rw [Operations.subst,head ok m fit]
  generalize (F.head F.key).subst sub = f at eq ⊢
  generalize F.ctors = cs at eq ⊢
  generalize F.index.isSome = b at cs ix eq ⊢
  cases ix with
  | none => exact eq
  | atTerm z =>
    rw [indexed,den,eq]
    exact forkRead GraphCode.laws cs _ (den z e)

/-- Every realization of a typed datum is a constructor value with
actual parameter, field, child and index evidence. No normalization
hypothesis enters this semantic observation. -/
theorem observe (ok : admit ds = true) (m : Declared ds F)
    (valid : Checker.Valid ds l) (r : Local ds l e) (fix : Fixed sub)
    (typed : Checker.Typing ds l x (indexed ((F.head F.key).subst sub) ix)) :
    let v := fun j => den (sub j) e
    ∃ (c : F.Ctor) (j : Nat) (p : D), F.ctors[j]? = some c ∧
      Args (Members F.ctors v) c.fields v (index ix e) p ∧
      den x e = make c.fields j p := by
  obtain ⟨fit,eq⟩ := interpreted ok m valid r fix typed
  have hx := sound ok typed r
  rw [eq] at hx
  exact (GraphCode.laws.decode (smallData ok m fit) _ _).mp hx

theorem noEmpty (ok : admit ds = true) (m : Declared ds F) (empty : F.ctors = [])
    (valid : Checker.Valid ds l) (r : Local ds l e) (fix : Fixed sub) :
    ¬ Checker.Typing ds l x (indexed ((F.head F.key).subst sub) ix) := by
  intro typed
  obtain ⟨c,j,p,h,_⟩ := observe ok m valid r fix typed
  rw [empty] at h
  contradiction

end Linea.Core.Mixed.Real

namespace Linea.Core.Mixed.Real
open Semantics
open Marked (Declared)
open Operations GraphCode
open Domain (D Val H app atom R)
open Linea.Core.Dispatch (indexed applyArgs ctorGrades)

variable {d : Nat} {ds : Library d} {F : Family d}

theorem sameCtor (ok : load ds = true) (m : Declared ds F)
    {c c' : F.Ctor} (hc : c ∈ F.ctors) {p p' : D} {j : Nat}
    (hit : F.ctors[j]? = some c')
    (eq : make c.fields (pos F c) p = make c'.fields j p') :
    c = c' ∧ p = p' := by
  have tagEq : tag (pos F c) p = tag j p' := congrArg (fun w => R (R w)) eq
  obtain ⟨pEq,rfl⟩ := GraphReal.tagInjective tagEq
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hc
  have g : F.ctors[i]? = some c := List.getElem?_eq_some_iff.mpr ⟨hi,e⟩
  rw [position ok m c i g] at pEq
  subst j
  exact ⟨Option.some.inj (g.symm.trans hit),rfl⟩

/-- Every closed normalization path reaches the same constructor and
field values as the semantic observation. The grade list comes from
syntactic canonical forms and includes the erased parameters. -/
theorem normalAgreement (ok : admit ds = true) (m : Declared ds F)
    {s : Subst (d+F.arity) (d+0)} {i : Index d F.index.isSome 0} {x y : Term d}
    (fix : Fixed s)
    (typed : Typed ds (n := 0) (types ds) x (indexed ((F.head F.key).subst s) i))
    (path : Steps (program ds) (n := 0) x y) (nf : Marked.Normal (program ds) (n := 0) y) :
    ∃ c ∈ F.ctors, ∃ xs : Dispatch.Args d, y = applyArgs (Dispatch.head (n := 0) c.key.level) xs ∧
      xs.map Prod.fst = ctorGrades F c ∧
      let p := pack (Operations.vals (Real.vals ds) (xs.drop F.arity))
      den x (Real.vals ds) = make c.fields (pos F c) p ∧
      Args (Members F.ctors (fun j => den (s j) (Real.vals ds))) c.fields
        (fun j => den (s j) (Real.vals ds)) (index i (Real.vals ds)) p := by
  have load := loaded ok
  have valid : Checker.Valid ds .empty := trivial
  have ty := preserve load valid typed path
  have split {b : Bool} (f : Term d) (j : Index d b 0) :
      indexed (n := 0) (d := d) f j = applyArgs f (Dispatch.suffix j) := by cases j <;> rfl
  rw [F.head_sub _ fix,split,Dispatch.many,← Dispatch.append] at ty
  obtain ⟨c,hc,xs,rfl,hg⟩ := ((Canonical.classify load ty rfl HEq.rfl nf).output load (m.family load)).value load m
  refine ⟨c,hc,xs,rfl,hg,?_⟩
  have equality := Graph.conversion (n := 0) (ds := ds) (e := Real.vals ds) (codes := codes ds) load pinned path.conv
  rw [feedArgs,Dispatch.head,den,constructor load m hc,feedCtor (n := 0) hg] at equality
  refine ⟨equality,?_⟩
  obtain ⟨c',j,p',hit,args,eq⟩ := observe ok m valid .empty fix typed
  obtain ⟨rfl,rfl⟩ := sameCtor load m hc hit (equality.symm.trans eq)
  exact args

theorem canonicity (ok : admit ds = true) (m : Declared ds F)
    {s : Subst (d+F.arity) (d+0)} {i : Index d F.index.isSome 0} {x : Term d}
    (fix : Fixed s)
    (typed : Typed ds (n := 0) (types ds) x (indexed ((F.head F.key).subst s) i))
    (sn : Marked.StronglyNormalizing (program ds) (n := 0) x) :
    ∃ y, Steps (program ds) (n := 0) x y ∧ Marked.Normal (program ds) (n := 0) y ∧ Value F (n := 0) y ∧
      den x (Real.vals ds) = den y (Real.vals ds) := by
  obtain ⟨y,path,nf⟩ := Checker.normalize ds (n := 0) x sn
  obtain ⟨c,hc,xs,eq,hg,_⟩ := normalAgreement ok m fix typed path nf
  exact ⟨y,path,nf,⟨c,hc,xs,eq,hg⟩,Graph.conversion (loaded ok) pinned path.conv⟩

end Linea.Core.Mixed.Real

namespace Linea.Core.Mixed.Real
open Semantics
open Marked (Declared)
open Operations GraphCode
open Linea.Core.Dispatch (applyArgs many indexed uniform)
open Domain (D Val)

variable {d n k : Nat} {ds : Library d} {l : Locals d n}
    {e : Val (d+n)} {Γ : Context (d+n)} {u i : Nat} {q : Grade}
    {f a : Term (d+n)} {x : Term (d+n)} {xs : Dispatch.Args (d+n)}
    {b : Term (d+(n+1))}

private theorem demand (w : Ready ds Γ) (p : Principal ds Γ f (.pi q a b))
    (h : Typed ds Γ (applyArgs f xs) (.univ i)) :
    ∃ t ts, xs = (q,t) :: ts := by
  cases xs with
  | nil => exact False.elim (Marked.univPi (disjoint w.load) (p.unique h).symm)
  | cons arg ts =>
    have argTy : Has ds Γ (.app arg.1 f arg.2) :=
      Has.head (xs := ts) ⟨_,h⟩
    obtain ⟨_,call⟩ := argTy
    obtain ⟨_,_,fn,_⟩ := call.app_inv
    have eq := ((p.unique fn).pi_inj (disjoint w.load)).1
    exact ⟨arg.2,ts,by rw [eq]⟩

private theorem done (w : Ready ds Γ) (p : Principal ds Γ f (.univ u))
    (h : Typed ds Γ (applyArgs f xs) (.univ i)) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons arg ts =>
    have argTy : Has ds Γ (.app arg.1 f arg.2) :=
      Has.head (xs := ts) ⟨_,h⟩
    obtain ⟨_,call⟩ := argTy
    obtain ⟨_,_,fn,_⟩ := call.app_inv
    exact False.elim (Marked.univPi (disjoint w.load) (p.unique fn))

private theorem peel (w : Ready ds Γ) {key : Key d} (p : Parameters d k)
    {T : Term (d+k)} (row : (key,p.bind T) ∈ Mixed.entries ds)
    (h : Typed ds Γ (applyArgs key.term xs) (.univ i)) :
    ∃ (s : Subst (d+k) (d+n)) (ys : Dispatch.Args (d+n)), Fixed s ∧
      applyArgs key.term xs = applyArgs (many .zero key.term (p.values s)) ys ∧
      Principal ds Γ (many .zero key.term (p.values s)) (T.subst s) := by
  induction p with
  | nil =>
    let s := Subst.ofLocals (n := 0) (m := n) (Nat.le_refl d) Fin.elim0
    have fix : Fixed s := Subst.preserves_ofLocals _ _
    exact ⟨s,xs,fix,rfl,Parameters.principal w .nil fix row (Has.head ⟨_,h⟩)⟩
  | @snoc k ps A ih =>
    obtain ⟨s,ys,fix,eq,pr⟩ := ih (T := .pi .zero A T) row
    rw [eq] at h
    rw [Term.subst] at pr
    obtain ⟨t,ts,rfl⟩ := demand w pr h
    let r : Subst (d+(k+1)) (d+n) := Slot.cons t s
    have fx : Fixed r := Dispatch.fixed_cons t fix
    have pr' := (pr.advance w (Has.head (xs := ts) ⟨_,h⟩)).2
    rw [Term.open_sub] at pr'
    refine ⟨r,ts,fx,?_,?_⟩
    · rw [eq]
      simp only [Parameters.values,many,uniform,List.map_append,Dispatch.append]
      rfl
    · simp only [Parameters.values,many,uniform,List.map_append,Dispatch.append]
      exact pr'

private theorem finish (w : Ready ds Γ) (o : Option (Term (d+k)))
    {s : Subst (d+k) (d+n)} (p : Principal ds Γ f (familyAt u s o))
    (h : Typed ds Γ (applyArgs f xs) (.univ i)) :
    ∃ j : Index d o.isSome n, applyArgs f xs = indexed f j := by
  cases o with
  | none =>
    rw [familyAt] at p
    rw [done w p h]
    exact ⟨.none,rfl⟩
  | some A =>
    rw [familyAt] at p
    obtain ⟨t,ts,rfl⟩ := demand w p h
    have pr := (p.advance w (Has.head (xs := ts) ⟨_,h⟩)).2
    change Principal ds Γ _ (.univ u) at pr
    rw [done w pr (xs := ts) h]
    exact ⟨.atTerm t,rfl⟩

variable {F : Family d}

theorem dataSpine (ok : load ds = true) (m : Declared ds F) (valid : Checker.Valid ds l)
    (typed : Checker.Typing ds l x (applyArgs (Dispatch.head F.key.level) xs)) :
    ∃ (s : Subst (d+F.arity) (d+n)) (ix : Index d F.index.isSome n), Fixed s ∧
      applyArgs (Dispatch.head F.key.level) xs = indexed ((F.head F.key).subst s) ix := by
  have w := Ready.ofValid valid ok
  obtain ⟨_,ty⟩ := typed.regular w.valid
  have row : (F.key, F.familyType) ∈ Mixed.entries ds :=
    familyEntry m
  unfold Family.familyType at row
  obtain ⟨s,ys,fix,eq,pr⟩ := peel w _ row ty
  change Typed ds _ (applyArgs F.key.term xs) _ at ty
  rw [eq] at ty
  have headTy := familyPrincipal w F (familyEntry m) fix (by rw [F.head_sub F.key fix]; exact ⟨_, pr.ty⟩)
  rw [F.head_sub F.key fix] at headTy
  obtain ⟨ix,rest⟩ := finish w F.index headTy ty
  exact ⟨s,ix,fix,by rw [F.head_sub _ fix]; exact eq.trans rest⟩

theorem data (ok : admit ds = true) (m : Declared ds F) (valid : Checker.Valid ds l)
    (r : Local ds l e)
    (typed : Checker.Typing ds l x (applyArgs (Dispatch.head F.key.level) xs)) :
    ∃ (s : Subst (d+F.arity) (d+n)) (ix : Index d F.index.isSome n), Fixed s ∧
      applyArgs (Dispatch.head F.key.level) xs = indexed ((F.head F.key).subst s) ix ∧
      let v := fun j => den (s j) e
      GraphBase.Fits (Real.vals ds) F.params v ∧
      den (applyArgs (Dispatch.head F.key.level) xs) e = code F.ctors v (index ix e) ∧
      ∃ (c : F.Ctor) (j : Nat) (p : D), F.ctors[j]? = some c ∧
        Args (Members F.ctors v) c.fields v (index ix e) p ∧ den x e = make c.fields j p := by
  obtain ⟨s,ix,fix,eq⟩ := dataSpine (loaded ok) m valid typed
  rw [eq] at typed
  obtain ⟨fit,interp⟩ := interpreted ok m valid r fix typed
  exact ⟨s,ix,fix,eq,fit,(congrArg (fun t => den t e) eq).trans interp,
    observe ok m valid r fix typed⟩

theorem empty (ok : admit ds = true) (m : Declared ds F) (vacant : F.ctors = [])
    (valid : Checker.Valid ds l) (r : Local ds l e) :
    ¬ Checker.Typing ds l x (applyArgs (Dispatch.head F.key.level) xs) := by
  intro typed
  obtain ⟨_,_,_,_,_,_,c,j,p,hj,_⟩ := data ok m valid r typed
  rw [vacant] at hj
  contradiction

theorem canonicalData (ok : admit ds = true) (m : Declared ds F)
    {x : Term d} {xs : Dispatch.Args d}
    (typed : Typed ds (n := 0) (types ds) x (applyArgs (Dispatch.head (n := 0) F.key.level) xs))
    (sn : Marked.StronglyNormalizing (program ds) (n := 0) x) :
    ∃ y, Steps (program ds) (n := 0) x y ∧ Marked.Normal (program ds) (n := 0) y ∧ Value F (n := 0) y ∧
      den x (Real.vals ds) = den y (Real.vals ds) := by
  have valid : Checker.Valid ds .empty := trivial
  obtain ⟨s,ix,fix,eq⟩ := dataSpine (loaded ok) m valid typed
  rw [eq] at typed
  exact canonicity ok m fix typed sn

end Linea.Core.Mixed.Real
