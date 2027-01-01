import Linea.Core.Mixed.MarkDispatchSat
import Linea.Core.Mixed.DataTypedRecovery

/-! Membership follows constructor paths in the full mixed program.
A method consumes children at their actual indices and receives the
recursive answers there. -/
namespace Linea.Core.Mixed.Marked.Indexed
open Dispatch
variable {d n k : Nat} {ds : Library d} {r : Rule d} {b : Bool}
  {s t : Subst (d+k) (d+n)} {P E F G c c' f w Y : Term (d+n)}
  {I : Term (d+n) → Pred (d+n)}

def IndexSN (ds : Library d) : Index d b n → Prop
  | .none => True
  | .atTerm i => StronglyNormalizing (program ds) i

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
  | .result i, [] => Conv (program ds) (i.applyTo F s) Y
  | .field _ a rest, (_,x)::xs =>
      I (a.subst s) x ∧ Payload ds I F Y (k := k+1) (Slot.cons x s) rest xs
  | .child _ i rest, (_,x)::xs =>
      I (i.applyTo F s) x ∧ Payload ds I F Y (k := k+1) (Slot.cons x s) rest xs
  | _, _ => False

structure Interpretation (ds : Library d) (I : Term (d+n) → Pred (d+n)) : Prop where
  conv : ∀ {A B}, Conv (program ds) A B → I A = I B
  app : ∀ {q A B f x}, I (.pi q A B) f → I A x → I (B.instantiate x) (.app q f x)

def result (P : Term (d+n)) (i : Index d b n) (x : Term (d+n)) :=
  Term.app .zero (indexed P i) x

/-- Derive method action from ordinary semantic application at the generated type.
The child index is evaluated at s, while the method was instantiated at t. -/
theorem supplyPi (M : Interpretation ds I) (D : Family d)
    {fs : Fields d b k} {xs : Args (d+n)}
    (ok : xs.map Prod.fst = fieldGrades fs)
    (h : Payload ds I F Y s fs xs)
    (rel : Related ds s t) (eF : Conv (program ds) F G) (ec : Conv (program ds) c c')
    (answers : ∀ i x, Child i x s fs xs →
      I (result P i x) (.app D.scrut (indexed E i) x))
    (method : I (D.method G P c' t fs) f) :
    ∃ i : Index d b n, Conv (program ds) (indexed F i) Y ∧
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
  | intro {j w} : StronglyNormalizing (program ds) w →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps (program ds) w (applyArgs (head a.key.level) ys) →
        Payload ds I (HeadAt D (CEnv D ys)) (indexed F j) (CEnv D ys) a.fields (Tail D ys)) →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps (program ds) w (applyArgs (head a.key.level) ys) →
        ∀ i x, Child i x (CEnv D ys) a.fields (Tail D ys) → Good i) →
      (∀ (a : D.Ctor) ys, pick D a.key.level = some a → ys.map Prod.fst = ctorGrades D a →
        Steps (program ds) w (applyArgs (head a.key.level) ys) →
        ∀ i x, Child i x (CEnv D ys) a.fields (Tail D ys) → Members ds D I F Good i x) →
      Members ds D I F Good j w

variable {D : Family d} {j : Index d D.index.isSome n} {Good : Index d D.index.isSome n → Prop}

theorem Members.sn (h : Members ds D I F Good j w) : StronglyNormalizing (program ds) w := by
  cases h with | intro sn => exact sn

theorem payloadEnd {fs : Fields d b k} {xs : Args (d+n)}
    (h : Payload ds I F Y s fs xs) : ∃ i : Index d b n, Conv (program ds) (indexed F i) Y := by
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

theorem argsGrades (hp : ps.length = D.arity) (hm : ms.length = D.ctors.length)
    (j : Index d D.index.isSome n) :
    (args D ps P ms j).map Prod.fst = elimGrades D := by
  have uniformGrades (q : Grade) (xs : List (Term (d+n))) :
      (uniform q xs).map Prod.fst = List.replicate xs.length q := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons,List.replicate_succ,← ih]
      rfl
  have suffixGrades {b} (i : Index d b n) :
      (suffix i).map Prod.fst = if b then [Grade.zero] else [] := by
    cases i <;> rfl
  rw [args,List.map_append,List.map_append,uniformGrades,uniformGrades,suffixGrades,
    List.length_append,List.length_singleton,hp,hm]
  rfl

theorem argsLen (hp : ps.length = D.arity) (hm : ms.length = D.ctors.length)
    (j : Index d D.index.isSome n) :
    (args D ps P ms j).length = (elimGrades D).length := by
  simpa only [List.length_map] using congrArg List.length (argsGrades (P := P) hp hm j)

theorem argsSn {j : Index d D.index.isSome n} (hp : ∀ p ∈ ps, StronglyNormalizing (program ds) p)
    (hm : ∀ m ∈ ms, StronglyNormalizing (program ds) m) (sp : StronglyNormalizing (program ds) P)
    (sj : IndexSN ds j) : ∀ z ∈ args D ps P ms j, StronglyNormalizing (program ds) z.2 := by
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
    exact ⟨a,List.mem_of_find?_eq_some hc,
      List.find?_some (p := fun c : D.Ctor => c.key.level.val == a.key.level.val) hc⟩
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

end Linea.Core.Mixed.Marked.Indexed
