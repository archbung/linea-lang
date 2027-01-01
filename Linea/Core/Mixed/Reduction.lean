import Linea.Core.Mixed.Code

/-! Compatible reduction for generated data and observation rules.
`parts` recovers both graded spines from a successful root. `step_subst`
uses that description to preserve a match when local variables change.
Neither direction of the match characterization requires separation. -/
namespace Linea.Core.Mixed
open Dispatch (Args head applyArgs view_args from_view head_inj replace apply_subst parameters_subst)

variable {d n m : Nat}

section Roots
variable {ds : Program d} {x y : Term (d+n)} {r : Code d} {c : Arm d}
  {j : Fin d} {xs ys : Args (d+n)} {s : Subst (d+n) (d+m)}

structure Match (ds : Program d) (r : Code d) (c : Arm d) (xs ys : Args (d+n)) : Prop where
  elim : lookup ds r.key = some r
  ctor : select r c.key = some c
  methods : xs.map Prod.fst = r.grades
  fields : ys.map Prod.fst = c.grades

def call (r : Code d) (c : Arm d) (xs ys : Args (d+n)) :=
  Term.app r.grade (applyArgs (head r.key) xs) (applyArgs (head c.key) ys)

theorem Match.step (h : Match ds r c xs ys) :
    step ds (call r c xs ys) = some (c.run xs ys) := by
  rw [call,Mixed.step,view_args,view_args,List.append_nil,List.append_nil]
  obtain ⟨e,k,hx,hy⟩ := h
  simp only [e,fire,k,hx,hy,and_self,ite_true]

theorem parts (h : step ds x = some y) :
    ∃ (r : Code d) (c : Arm d) (xs ys : Args (d+n)), Match ds r c xs ys ∧
      x = call r c xs ys ∧ y = c.run xs ys := by
  cases x with
  | app q f z =>
    rw [step] at h
    split at h <;> try contradiction
    rename_i e xs a ys hf hz
    split at h <;> try contradiction
    rename_i r hd
    rw [fire] at h
    split at h <;> try contradiction
    rename_i c hc
    split at h <;> try contradiction
    rename_i ok
    obtain ⟨rfl,hx,hy⟩ := ok
    have he : r.key = e := by
      have eq := List.find?_some hd
      exact Fin.ext (Nat.eq_of_beq_eq_true eq)
    have ha : c.key = a := by
      have eq := List.find?_some hc
      exact Fin.ext (Nat.eq_of_beq_eq_true eq)
    subst e a
    exact ⟨r,c,xs,ys,⟨hd,hc,hx,hy⟩,by
      change Term.app _ (applyArgs f []) (applyArgs z []) = _
      rw [from_view hf,from_view hz]
      rfl,
      (Option.some.inj h).symm⟩
  | _ => simp [step] at h

theorem step_head (r : step ds (applyArgs (head j) xs) = some y) :
    ∃ D : Code d, lookup ds j = some D ∧ xs.length = D.grades.length + 1 := by
  obtain ⟨D,c,us,vs,h,e,_⟩ := parts r
  have eq : applyArgs (head j) xs = applyArgs (head D.key)
      (us ++ [(D.grade,applyArgs (head c.key) vs)]) := by
    rw [Dispatch.append]
    exact e
  obtain ⟨rfl,rfl⟩ := head_inj eq
  exact ⟨_,h.elim,by simp [← h.methods]⟩

theorem Match.subst (h : Match ds r c xs ys) (s : Subst (d+n) (d+m)) :
    Match ds r c (replace s xs) (replace s ys) := by
  have grades (zs : Args (d+n)) : (replace s zs).map Prod.fst = zs.map Prod.fst := by
    rw [replace, List.map_map]
    rfl
  exact ⟨h.elim,h.ctor,(grades xs).trans h.methods,(grades ys).trans h.fields⟩

theorem call_subst (p : Fixed s) (r : Code d) (c : Arm d) (xs ys : Args (d+n)) :
    (call r c xs ys).subst s = call r c (replace s xs) (replace s ys) := by
  simp only [call, Term.subst, apply_subst, head, p r.key, p c.key]
  rfl

theorem Arm.run_subst (p : Fixed s) (c : Arm d) (xs ys : Args (d+n)) :
    (c.run xs ys).subst s = c.run (replace s xs) (replace s ys) := by
  rw [run, run, Term.subst_subst, parameters_subst p, replace, List.map_append]
  rfl

/-- Substitution fixing the declaration prefix preserves successful roots.
It may expose new ones by replacing a local head. -/
theorem step_subst {t u : Term (d+n)} (p : Fixed s) (h : step ds t = some u) :
    step ds (t.subst s) = some (u.subst s) := by
  obtain ⟨r,c,xs,ys,m,rfl,rfl⟩ := parts h
  rw [call_subst p, Arm.run_subst p]
  exact (m.subst s).step

end Roots

/-- Grade-matched β and successful generated ι in every term position. -/
inductive Step (ds : Program d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | root : Mixed.step ds t = some u → Step ds t u
  | beta : Step ds (.app q (.lam q a b) x) (b.instantiate x)
  | piL : Step ds a c → Step ds (.pi q a b) (.pi q c b)
  | piR {n : Nat} {b e : Term (d+(n+1))} {q} {a : Term (d+n)} :
      Step ds b e → Step ds (.pi q a b) (.pi q a e)
  | lamL : Step ds a c → Step ds (.lam q a b) (.lam q c b)
  | lamR {n : Nat} {b e : Term (d+(n+1))} {q} {a : Term (d+n)} :
      Step ds b e → Step ds (.lam q a b) (.lam q a e)
  | appL : Step ds a c → Step ds (.app q a b) (.app q c b)
  | appR : Step ds b e → Step ds (.app q a b) (.app q a e)

abbrev Steps (ds : Program d) {n : Nat} := Path (@Step d ds n)

inductive Conv (ds : Program d) : {n : Nat} → Term (d+n) → Term (d+n) → Prop where
  | red : Step ds a b → Conv ds a b
  | refl (a) : Conv ds a a
  | symm : Conv ds a b → Conv ds b a
  | trans : Conv ds a b → Conv ds b c → Conv ds a c

variable {ds : Program d} {a c f g x y : Term (d+n)} {b e : Term (d+(n+1))}

theorem Step.subst (h : Step ds a c) {s : Subst (d+n) (d+m)} (p : Fixed s) :
    Step ds (a.subst s) (c.subst s) := by
  induction h generalizing m with
  | root r => exact .root (Mixed.step_subst p r)
  | beta =>
    rw [Term.subst_instantiate]
    exact .beta
  | piL _ ih => exact .piL (ih p)
  | piR _ ih => exact .piR (ih p.lift)
  | lamL _ ih => exact .lamL (ih p)
  | lamR _ ih => exact .lamR (ih p.lift)
  | appL _ ih => exact .appL (ih p)
  | appR _ ih => exact .appR (ih p)

theorem Steps.subst (h : Steps ds a c) {s : Subst (d+n) (d+m)} (p : Fixed s) :
    Steps ds (a.subst s) (c.subst s) := h.map (Term.subst s) (fun r => r.subst p)

theorem Steps.conv (h : Steps ds a c) : Conv ds a c := by
  induction h with
  | nil => exact .refl _
  | snoc _ r ih => exact ih.trans (.red r)

theorem Conv.map (h : Conv ds a c) (F : Term (d+n) → Term (d+m))
    (p : ∀ {u v}, Step ds u v → Step ds (F u) (F v)) : Conv ds (F a) (F c) := by
  induction h with
  | red r => exact .red (p r)
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem Conv.subst (h : Conv ds a c) {s : Subst (d+n) (d+m)} (p : Fixed s) :
    Conv ds (a.subst s) (c.subst s) := h.map (Term.subst s) (fun r => r.subst p)

theorem Conv.rename (h : Conv ds a c) {r : Ren (d+n) (d+m)} (p : Ren.Fixed r) :
    Conv ds (a.rename r) (c.rename r) := by
  rw [Term.rename_eq_subst, Term.rename_eq_subst]
  exact h.subst p.images

theorem Conv.pi (q) (h : Conv ds a c) (k : Conv ds b e) :
    Conv ds (.pi q a b) (.pi q c e) :=
  (h.map (fun t => .pi q t b) Step.piL).trans (k.map (Term.pi q c) Step.piR)

theorem Conv.lam (q) (h : Conv ds a c) (k : Conv ds b e) :
    Conv ds (.lam q a b) (.lam q c e) :=
  (h.map (fun t => .lam q t b) Step.lamL).trans (k.map (Term.lam q c) Step.lamR)

theorem Conv.app (q) (h : Conv ds f g) (k : Conv ds x y) :
    Conv ds (.app q f x) (.app q g y) :=
  (h.map (fun t => .app q t x) Step.appL).trans (k.map (Term.app q g) Step.appR)

theorem Conv.instantiate (h : Conv ds b e) (k : Conv ds x y) :
    Conv ds (b.instantiate x) (e.instantiate y) :=
  have r := Conv.app .one (Conv.lam .one (.refl (.univ 0)) h) k
  (Conv.red Step.beta).symm.trans (r.trans (.red .beta))

end Linea.Core.Mixed
