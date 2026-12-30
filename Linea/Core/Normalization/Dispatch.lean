import Linea.Core.Preservation
import Linea.Core.Checker
import Linea.Core.Reducibility

/-! Follow a saturated eliminator through dispatch. contractEq identifies
the chosen method call and eliminate handles recursive answers. -/
namespace Linea.Core.Reducibility.Indexed
open Linea.Core Dispatch Reducibility
variable {d n k : Nat} {ds : Library d} {r : Rule d} {b : Bool}
  {s t : Subst (d+k) (d+n)} {P E F G c c' f w Y : Term (d+n)}
  {I : Term (d+n) → Pred (d+n)}

def IndexSN (ds : Library d) : Index d b n → Prop
  | .none => True
  | .atTerm i => StronglyNormalizing ds i

/-- Which children actually occur, including their evaluated constructor indices. -/
def Child (j : Index d b n) (x : Term (d+n)) {k} (s : Subst (d+k) (d+n)) :
    Fields d b k → Args (d+n) → Prop
  | .field _ _ rest, (_,y)::ys => Child j x (k := k+1) (Slot.cons y s) rest ys
  | .child _ i rest, (_,y)::ys =>
      (j = i.eval s ∧ x = y) ∨ Child j x (k := k+1) (Slot.cons y s) rest ys
  | _,_ => False

/-- Read the actual constructor telescope, including a conversion at the result. -/
def Payload (ds : Library d) (I : Term (d+n) → Pred (d+n)) (F Y : Term (d+n))
    {k} (s : Subst (d+k) (d+n)) : Fields d b k → Args (d+n) → Prop
  | .result i, [] => Conv ds (i.applyTo F s) Y
  | .field _ a rest, (_,x)::xs =>
      I (a.subst s) x ∧ Payload ds I F Y (k := k+1) (Slot.cons x s) rest xs
  | .child _ i rest, (_,x)::xs =>
      I (i.applyTo F s) x ∧ Payload ds I F Y (k := k+1) (Slot.cons x s) rest xs
  | _, _ => False

structure Interpretation (ds : Library d) (I : Term (d+n) → Pred (d+n)) : Prop where
  conv : ∀ {A B}, Conv ds A B → I A = I B
  app : ∀ {q A B f x}, I (.pi q A B) f → I A x → I (B.instantiate x) (.app q f x)

def result (P : Term (d+n)) (i : Index d b n) (x : Term (d+n)) :=
  Term.app .zero (indexed P i) x

/-- Derive method action from ordinary semantic application at the generated type.
The child index is evaluated at s, while the method was instantiated at t. -/
theorem supplyPi (M : Interpretation ds I) (D : Family d)
    {fs : Fields d b k} {xs : Args (d+n)}
    (ok : xs.map Prod.fst = fieldGrades fs)
    (h : Payload ds I F Y s fs xs)
    (rel : Related ds s t) (eF : Conv ds F G) (ec : Conv ds c c')
    (answers : ∀ i x, Child i x s fs xs →
      I (result P i x) (.app D.scrut (indexed E i) x))
    (method : I (D.method G P c' t fs) f) :
    ∃ i : Index d b n, Conv ds (indexed F i) Y ∧
      I (result P i (applyArgs c xs)) (supply D E f s fs xs) := by
  induction fs generalizing c c' f xs with
  | result i =>
    cases xs with
    | cons => contradiction
    | nil =>
      rw [Payload] at h
      refine ⟨i.eval s,by rw [Index.eval_eq]; exact h,?_⟩
      rw [result,Index.eval_eq,show applyArgs c [] = c from rfl,M.conv (Conv.app .zero (rel.index i (.refl P)) ec)]
      exact method
  | field q a fs ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      obtain ⟨rfl,tail⟩ := List.cons.inj ok
      rw [Payload] at h
      obtain ⟨hx,h⟩ := h
      rw [M.conv (rel.sub a)] at hx
      rw [Family.method] at method
      have N := M.app method hx
      rw [Family.open_method] at N
      exact ih tail h (rel.push (.refl x)) (.app _ ec (.refl x))
        (fun i y e => answers i y (by rw [Child]; exact e)) N
  | child q j fs ih =>
    cases xs with
    | nil => contradiction
    | cons p xs =>
      obtain ⟨_,x⟩ := p
      obtain ⟨rfl,tail⟩ := List.cons.inj ok
      rw [Payload] at h
      obtain ⟨hx,h⟩ := h
      rw [M.conv (rel.index j eF)] at hx
      rw [Family.method] at method
      have N := M.app method hx
      rw [Term.open_pi,Term.open_app,Term.instantiate_weaken,Term.open_var,Term.subst_weaken] at N
      have U := answers (j.eval s) x (by rw [Child]; exact .inl ⟨rfl,rfl⟩)
      rw [result,Index.eval_eq,Index.eval_eq,M.conv (Conv.app .zero (rel.index j (.refl P)) (.refl x))] at U
      have A := M.app N U
      rw [Term.instantiate_weaken] at A
      change I ((D.method (n := n+1) _ _ _ _ fs).instantiate x) _ at A
      rw [Family.open_method] at A
      exact ih tail h (rel.push (.refl x)) (.app _ ec (.refl x))
        (fun i y e => answers i y (by rw [Child]; exact .inr e)) A

abbrev Tail (D : Family d) (ys : Args (d+n)) := ys.drop D.arity
abbrev CEnv (D : Family d) (ys : Args (d+n)) := parameters (d := d) D.arity ys
abbrev HeadAt (D : Family d) (s : Subst (d+D.arity) (d+n)) := (D.head D.key).subst s

/-- Membership does not depend on a motive, chosen rule or methods. -/
inductive Members (ds : Library d) (D : Family d) (I : Term (d+n) → Pred (d+n))
    (F : Term (d+n)) (Good : Index d D.index.isSome n → Prop) : Index d D.index.isSome n → Term (d+n) → Prop where
  | intro {j w} : StronglyNormalizing ds w →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps ds w (applyArgs (head a.key.level) ys) →
        Payload ds I (HeadAt D (CEnv D ys)) (indexed F j) (CEnv D ys) a.fields (Tail D ys)) →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps ds w (applyArgs (head a.key.level) ys) →
        ∀ i x, Child i x (CEnv D ys) a.fields (Tail D ys) → Good i) →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps ds w (applyArgs (head a.key.level) ys) →
        ∀ i x, Child i x (CEnv D ys) a.fields (Tail D ys) → Members ds D I F Good i x) →
      Members ds D I F Good j w

variable {D : Family d} {j : Index d D.index.isSome n} {Good : Index d D.index.isSome n → Prop}

theorem Members.sn (h : Members ds D I F Good j w) : StronglyNormalizing ds w := by
  cases h with | intro sn => exact sn

theorem memberCandidateOfRigid (rigid : ∀ a : D.Ctor, pick D a.key.level = some a → find ds a.key.level = none) :
    Candidate ds (Members ds D I F Good j) := by
  refine ⟨Members.sn,?_,?_⟩
  · intro x y hx p
    cases hx with
    | intro sn a b c =>
      exact .intro (snCandidate.down sn p) (fun u v t r s => a u v t r (p.trans s))
        (fun u v t r s => b u v t r (p.trans s)) (fun u v t r s => c u v t r (p.trans s))
  · intro x sx ih
    have via (a : D.Ctor) (ys : Args (d+n)) (k : pick D a.key.level = some a)
        (p : Steps ds x (applyArgs (head a.key.level) ys)) :
        ∃ y, Members ds D I F Good j y ∧ Steps ds y (applyArgs (head a.key.level) ys) := by
      suffices h : ∀ z, Steps ds x z → x = z ∨ ∃ y, Step ds x y ∧ Steps ds y z by
        rcases h _ p with e|⟨y,t,u⟩
        · rw [e] at sx
          obtain ⟨_,h,_⟩ := sx.view [] (view_args _ _ _)
          rw [rigid a k] at h
          contradiction
        · exact ⟨_,ih y t,u⟩
      intro z t
      induction t with
      | nil => exact .inl rfl
      | snoc _ e i =>
        rcases i with rfl|⟨y,u,v⟩
        · exact .inr ⟨_,e,.nil⟩
        · exact .inr ⟨_,u,.snoc v e⟩
    refine .intro (.intro _ fun y t => (ih y t).sn) ?_ ?_ ?_
    all_goals
      intro a ys k h p
      obtain ⟨y,hy,t⟩ := via a ys k p
      cases hy with
      | intro _ u v z => first | exact u a ys k h t | exact v a ys k h t | exact z a ys k h t

theorem memberCandidate (ok : ds.load = true) (mem : D ∈ ds) :
    Candidate ds (Members ds D I F Good j) :=
  memberCandidateOfRigid fun a k => disjoint ok mem (.tail _ (List.mem_map.mpr ⟨a,List.mem_of_find?_eq_some k,rfl⟩))

theorem selectedCandidate (ok : ds.load = true) (hd : find ds r.key.level = some r)
    {j : Index d r.scheme.index.isSome n} {Good : Index d r.scheme.index.isSome n → Prop} :
    Candidate ds (Members ds r.scheme I F Good j) :=
  memberCandidateOfRigid fun a k =>
    disjoint ok (selected hd).1 (.tail _ (List.mem_map.mpr ⟨a,List.mem_of_find?_eq_some k,rfl⟩))

theorem payloadEnd {fs : Fields d b k} {xs : Args (d+n)}
    (h : Payload ds I F Y s fs xs) : ∃ i : Index d b n, Conv ds (indexed F i) Y := by
  induction fs generalizing xs with
  | result i =>
    cases xs <;> simp only [Payload] at h
    · exact ⟨i.eval s,by rw [Index.eval_eq]; exact h⟩
  | field _ _ _ ih | child _ _ _ ih =>
    cases xs <;> simp only [Payload] at h
    · exact ih h.2

theorem ctorView {a : D.Ctor} {ys : Args (d+n)} (e : ys.map Prod.fst = ctorGrades D a) :
    (Tail D ys).map Prod.fst = fieldGrades a.fields ∧
    applyArgs (head a.key.level) ys = applyArgs ((D.head a.key).subst (CEnv D ys)) (Tail D ys) := by
  have g : (ys.take D.arity).map Prod.fst = List.replicate D.arity Grade.zero := by
    rw [List.map_take,e,ctorGrades]
    exact List.take_left' (by simp)
  refine ⟨by rw [Tail,List.map_drop,e,ctorGrades]; exact List.drop_left' (by simp),?_⟩
  let qs := (ys.take D.arity).map Prod.snd
  have eq : uniform .zero qs = ys.take D.arity := by
    suffices aux : ∀ (zs : Args (d+n)) l, zs.map Prod.fst = List.replicate l Grade.zero →
        uniform .zero (zs.map Prod.snd) = zs from aux _ _ g
    intro zs
    induction zs with
    | nil => intros; rfl
    | cons p zs ih =>
      obtain ⟨q,x⟩ := p
      intro l h
      cases l with
      | zero => contradiction
      | succ l =>
        rw [List.replicate_succ] at h
        obtain ⟨rfl,e⟩ := List.cons.inj h
        exact congrArg (List.cons (.zero,x)) (ih l e)
  have fix : Fixed (CEnv D ys) := Subst.preserves_ofLocals _ _
  have same : CEnv D ys = env D.arity qs := by
    funext z
    cases z using Slot.cases (d := d) (n := D.arity) with
    | g j => rw [fix j,env_fixed _ j]
    | l j =>
      simp only [CEnv,env,parameters,Subst.ofLocals_loc,arg,eq]
      rw [List.getElem?_take_of_lt (by omega)]
  have len : qs.length = D.arity := by simpa [qs] using congrArg List.length g
  rw [D.head_sub _ fix,same,D.params.back _ len,many,eq,Tail,← Dispatch.append,List.take_append_drop]
  rfl

variable {xs ys : Args (d+n)} {q : Grade}

theorem prefixOfArgs {l : Fin d} (sn : ∀ z ∈ xs, StronglyNormalizing ds z.2)
    (short : Short ds l xs.length) :
    Prefix ds l xs.length (applyArgs (head l) xs) := by
  rw [← List.reverse_reverse xs] at sn short ⊢
  generalize xs.reverse = vs at sn short ⊢
  induction vs with
  | nil => exact Prefix.head _
  | cons p vs ih =>
    obtain ⟨q,x⟩ := p
    rw [List.reverse_cons] at sn short ⊢
    rw [List.length_append,List.length_singleton] at short
    have pr := ih (fun z hz => sn _ (List.mem_append_left _ hz))
      (fun u h => Nat.le_of_succ_le (short u h))
    rw [Dispatch.append,List.length_append,List.length_singleton]
    exact pr.arg short _ (sn (q,x) (by simp))

/-- Contract first, then reduce each copy. -/
theorem liftRoot {a : r.owner.Ctor} {g : Term (d+n)}
    (hd : find ds r.key.level = some r)
    (len : xs.length = (elimGrades r.owner).length)
    (p : Steps ds (applyArgs (head r.key.level) xs) g) :
    ∃ vs, g = applyArgs (head r.key.level) vs ∧ xs.map Prod.fst = vs.map Prod.fst ∧
      Steps ds (contract r a xs ys) (contract r a vs ys) := by
  induction p with
  | nil => exact ⟨xs,rfl,rfl,.nil⟩
  | snoc _ e ih =>
    obtain ⟨zs,rfl,eq,path⟩ := ih
    have ll : zs.length = xs.length := by simpa using congrArg List.length eq.symm
    obtain ⟨vs,rfl,rel⟩ := (step_par e).spine_inv (by
      intro us l t ce
      obtain ⟨u,h,k⟩ := step_head ce
      rw [hd] at h
      cases h
      omega)
    have idrel : ArgsRel (Par ds) ys ys := by
      clear path
      induction ys with
      | nil => exact .nil
      | cons h _ ih => exact .cons (.refl h.2) ih
    exact ⟨vs,rfl,eq.trans rel.grades,path.trans (ArgsRel.contract_rel r a rel idrel).steps⟩

theorem saturated {j : Fin d} {X : Pred (d+n)}
    (hd : find ds j = some r) (key : r.key.level = j)
    (len : xs.length = (elimGrades r.owner).length)
    (sn : ∀ z ∈ xs, StronglyNormalizing ds z.2) (sw : StronglyNormalizing ds w)
    (cx : Candidate ds X)
    (roots : ∀ (a : r.owner.Ctor) ys, pick r.owner a.key.level = some a →
        ys.map Prod.fst = ctorGrades r.owner a → Steps ds w (applyArgs (head a.key.level) ys) →
        X (contract r a xs ys)) :
    X (.app r.scrut (applyArgs (head j) xs) w) := by
  subst j
  have pre := prefixOfArgs (l := r.key.level) sn (by
    intro u h
    rw [hd] at h
    cases h
    exact Nat.le_of_eq len)
  refine application cx pre.sn sw (fun v y p _ => pre.saturated hd len v y p) pre.noBeta ?_
  intro g z u p s e
  obtain ⟨r',a,vs,ys,m,eq,rfl⟩ := parts e
  rw [call] at eq
  obtain ⟨_,rfl,rfl⟩ := Term.app.inj eq
  obtain ⟨us,eq,_⟩ := pre.shape _ p
  have h := m.elim
  rw [(head_inj eq).1,hd] at h
  cases h
  obtain ⟨as,eq,_,path⟩ := liftRoot (a := a) (ys := ys) hd len p
  rw [← (head_inj eq).2] at path
  exact cx.down (roots a ys m.ctor m.fields s) path

variable {ps ms : List (Term (d+n))}
abbrev slotOf (D : Family d) (a : D.Ctor) :=
  D.ctors.findIdx (fun c => c.key.level.val == a.key.level.val)

def args (D : Family d) (ps : List (Term (d+n))) (P : Term (d+n))
    (ms : List (Term (d+n))) (j : Index d D.index.isSome n) :=
  uniform .zero (ps ++ [P]) ++ uniform D.methodGrade ms ++ suffix j

theorem argsEq (D : Family d) (ps : List (Term (d+n))) (P : Term (d+n))
    (ms : List (Term (d+n))) (j : Index d D.index.isSome n) :
    indexed (block D ps P ms) j = applyArgs (head D.elim.level) (args D ps P ms j) := by
  rw [args,Dispatch.append,Dispatch.append,uniform,List.map_append,Dispatch.append]
  generalize D.index.isSome = b at j
  cases j <;> rfl

theorem argsLen (hp : ps.length = D.arity) (hm : ms.length = D.ctors.length)
    (j : Index d D.index.isSome n) :
    (args D ps P ms j).length = (elimGrades D).length := by
  unfold args elimGrades
  have h {b} (i : Index d b n) : (suffix i).length = (if b then [Grade.zero] else []).length := by
    cases i <;> rfl
  simp only [List.length_append,h,uniform,List.length_map,hp,hm,List.length_replicate]
  rfl

theorem argsSn {j : Index d D.index.isSome n} (hp : ∀ p ∈ ps, StronglyNormalizing ds p)
    (hm : ∀ m ∈ ms, StronglyNormalizing ds m) (sp : StronglyNormalizing ds P)
    (sj : IndexSN ds j) : ∀ z ∈ args D ps P ms j, StronglyNormalizing ds z.2 := by
  intro z hz
  rcases List.mem_append.mp hz with h|h
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨x,k,rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp k with a|a
      · exact hp _ a
      · cases List.mem_singleton.mp a; exact sp
    · obtain ⟨x,k,rfl⟩ := List.mem_map.mp h
      exact hm _ k
  · clear hz
    generalize D.index.isSome = b at j
    cases j
    · contradiction
    · cases List.mem_singleton.mp h; exact sj

theorem contractEq (hp : ps.length = r.scheme.arity) (hm : ms.length = r.scheme.ctors.length)
    (a : r.scheme.Ctor) (j : Index d r.scheme.index.isSome n) (ys : Args (d+n))
    (hc : pick r.owner a.key.level = some a) :
    ∃ f, ms[slotOf r.scheme a]? = some f ∧
      contract r a (args r.scheme ps P ms j) ys =
        supply r.scheme (block r.scheme ps P ms) f (CEnv r.scheme ys) a.fields (Tail r.scheme ys) := by
  let D := r.scheme
  let u := uniform .zero (ps ++ [P])
  let v := uniform D.methodGrade ms
  let l := slotOf D a
  change ps.length = D.arity at hp
  change ms.length = D.ctors.length at hm
  have bound : l < ms.length := by
    rw [hm]
    apply List.findIdx_lt_length_of_exists
    exact ⟨a,List.mem_of_find?_eq_some hc,List.find?_some (p := fun c : D.Ctor => c.key.level.val == a.key.level.val) hc⟩
  refine ⟨ms[l],List.getElem?_eq_getElem bound,?_⟩
  have len : u.length = D.arity+1 := by simp [u,uniform,hp]
  have tk : (u ++ v ++ suffix j).take (D.arity+1+D.ctors.length) = u ++ v :=
    List.take_left' (by simp [len,v,uniform,hm])
  have sel : arg (u ++ v ++ suffix j) (D.arity+1+l) = ms[l] := by
    rw [List.append_assoc,arg,List.getElem?_append_right (by rw [len]; omega),len,Nat.add_sub_cancel_left]
    unfold v uniform
    rw [List.getElem?_append_left (by simpa),List.getElem?_map,List.getElem?_eq_getElem bound]
    rfl
  change supply D (applyArgs D.elim.term ((u ++ v ++ suffix j).take (D.arity+1+D.ctors.length)))
    (arg (u ++ v ++ suffix j) (D.arity+1+l)) _ _ _ = _
  rw [tk,sel,Dispatch.append]
  simp only [u,uniform,List.map_append,Dispatch.append]
  rfl

abbrev FamilyAt (D : Family d) (ps : List (Term (d+n))) :=
  HeadAt D (env D.arity ps)

def Action (ds : Library d) (D : Family d) (ps : List (Term (d+n))) (P : Term (d+n))
    (ms : List (Term (d+n))) (I : Term (d+n) → Pred (d+n)) :=
  ∀ (a : D.Ctor) ys (j : Index d D.index.isSome n) f, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
    ms[slotOf D a]? = some f →
    Payload ds I (HeadAt D (CEnv D ys)) (indexed (FamilyAt D ps) j) (CEnv D ys) a.fields (Tail D ys) →
    (∀ i x, Child i x (CEnv D ys) a.fields (Tail D ys) →
      I (result P i x) (.app D.scrut (indexed (block D ps P ms) i) x)) →
    I (result P j (applyArgs (head a.key.level) ys))
      (supply D (block D ps P ms) f (CEnv D ys) a.fields (Tail D ys))

def Methods (D : Family d) (ps : List (Term (d+n))) (P : Term (d+n))
    (ms : List (Term (d+n))) (I : Term (d+n) → Pred (d+n)) :=
  ∀ (a : D.Ctor) f, pick D a.key.level = some a → ms[slotOf D a]? = some f →
    I (D.method (FamilyAt D ps) P ((D.head a.key).subst (env D.arity ps)) (env D.arity ps) a.fields) f

theorem actionPi (ok : ds.load = true) (hd : find ds r.key.level = some r)
    (M : Interpretation ds I) (methods : Methods r.scheme ps P ms I) :
    Action ds r.scheme ps P ms I := by
  intro a ys j f k h sel payload answers
  obtain ⟨i,e⟩ := payloadEnd payload
  have fix : Fixed (CEnv r.scheme ys) := Subst.preserves_ofLocals _ _
  have mem := (selected hd).1
  have rel := (r.owner.inject ok mem fix (env_fixed ps) e).1
  obtain ⟨gs,eq⟩ := ctorView h
  obtain ⟨i',e',value⟩ := supplyPi M r.scheme gs payload rel (rel.sub (r.scheme.head r.scheme.key))
    (rel.sub (r.scheme.head a.key)) answers (methods a f k sel)
  have indexEq := (r.owner.inject ok mem fix (env_fixed ps) e').2 P
  rw [eq,result,← M.conv (Conv.app .zero indexEq (.refl _))]
  exact value

/-- Any generated rule, with an optional erased index. -/
theorem eliminate (hd : find ds r.key.level = some r)
    (hp : ps.length = r.scheme.arity) (hm : ms.length = r.scheme.ctors.length)
    (sp : ∀ p ∈ ps, StronglyNormalizing ds p) (sm : ∀ m ∈ ms, StronglyNormalizing ds m)
    (sP : StronglyNormalizing ds P)
    (coh : ∀ {A B}, Conv ds A B → I A = I B)
    {Gd : Index d r.scheme.index.isSome n → Prop}
    (norm : ∀ i, Gd i → IndexSN ds i)
    (motive : ∀ i x, Gd i → Members ds r.scheme I (FamilyAt r.scheme ps) Gd i x → Candidate ds (I (result P i x)))
    (act : Action ds r.scheme ps P ms I)
    {j : Index d r.scheme.index.isSome n}
    (sj : Gd j) (hw : Members ds r.scheme I (FamilyAt r.scheme ps) Gd j w) :
    I (result P j w) (.app r.scrut (indexed (block r.scheme ps P ms) j) w) := by
  induction hw with
  | @intro j w sn payload indices kids ih =>
    have goal := motive j w sj (.intro sn payload indices kids)
    rw [argsEq]
    refine saturated hd rfl (argsLen hp hm j) (argsSn sp sm sP (norm _ sj)) sn goal ?_
    intro a ys k h path
    obtain ⟨f,sel,eq⟩ := contractEq (P := P) hp hm a j ys k
    rw [eq]
    have H := act a ys j f k h sel (payload a ys k h path)
      (fun i x child => ih a ys k h path i x child (indices a ys k h path i x child))
    rw [result,coh (Conv.app .zero (.refl _) path.conv)]
    exact H

theorem eliminatePi (ok : ds.load = true) (hd : find ds r.key.level = some r)
    (hp : ps.length = r.scheme.arity) (hm : ms.length = r.scheme.ctors.length)
    (sp : ∀ p ∈ ps, StronglyNormalizing ds p) (sm : ∀ m ∈ ms, StronglyNormalizing ds m)
    (sP : StronglyNormalizing ds P) (M : Interpretation ds I)
    {Gd : Index d r.scheme.index.isSome n → Prop}
    (norm : ∀ i, Gd i → IndexSN ds i)
    (motive : ∀ i x, Gd i → Members ds r.scheme I (FamilyAt r.scheme ps) Gd i x → Candidate ds (I (result P i x)))
    (methods : Methods r.scheme ps P ms I)
    {j : Index d r.scheme.index.isSome n}
    (sj : Gd j) (hw : Members ds r.scheme I (FamilyAt r.scheme ps) Gd j w) :
    I (result P j w) (.app r.scrut (indexed (block r.scheme ps P ms) j) w) :=
  eliminate hd hp hm sp sm sP M.conv norm motive (actionPi ok hd M methods) sj hw

theorem eliminateSNIndex (ok : ds.load = true) (hd : find ds r.key.level = some r)
    (hp : ps.length = r.scheme.arity) (hm : ms.length = r.scheme.ctors.length)
    (sp : ∀ p ∈ ps, StronglyNormalizing ds p) (sm : ∀ m ∈ ms, StronglyNormalizing ds m)
    (sP : StronglyNormalizing ds P) (M : Interpretation ds I)
    (motive : ∀ i x, Members ds r.scheme I (FamilyAt r.scheme ps) (IndexSN ds) i x →
      Candidate ds (I (result P i x)))
    (methods : Methods r.scheme ps P ms I)
    {j : Index d r.scheme.index.isSome n}
    (sj : IndexSN ds j) (hw : Members ds r.scheme I (FamilyAt r.scheme ps) (IndexSN ds) j w) :
    I (result P j w) (.app r.scrut (indexed (block r.scheme ps P ms) j) w) :=
  eliminatePi ok hd hp hm sp sm sP M (fun _ a => a) (fun i x _ => motive i x) methods sj hw

end Linea.Core.Reducibility.Indexed
