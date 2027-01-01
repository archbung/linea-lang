import Linea.Core.Mixed.Action
import Linea.Core.Support

/-! The mapper substitutes the source annotations and applies the target
constructors. Track the support of both, including delayed reply indices. -/
namespace Linea.Core.Mixed.ArmScope
variable {d n k : Nat} {p : Fin d → Prop}

private theorem fresh : Uses (n := n+1) p (.var 0) := by
  rw [Uses, Uses.push]
  exact True.intro

private theorem wk {x : Term (d+n)} (h : Uses p x) : Uses (n := n+1) p x.weaken := by
  rw [Uses, Uses.push]
  exact Within.rename h (s := Fin.succ) (fun _ h => h)

private theorem under {q} {a : Term (d+n)} {b : Term (d+(n+1))}
    (ha : Uses p a) (hb : Uses (n := n+1) p b) :
    Uses p (.pi q a b) ∧ Uses p (.lam q a b) := by
  rw [Uses, Uses.push] at hb
  exact ⟨⟨ha,hb⟩,⟨ha,hb⟩⟩

private theorem earlierCons (j : Fin d) :
    Slot.cons true (earlier (k := k) j) = earlier (k := k+1) j := by
  funext i
  cases i using Slot.cases (d := d) (n := k+1) with
  | l i =>
    rw [earlier, Slot.split_loc]
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change earlier j (Slot.loc i) = true
      rw [earlier, Slot.split_loc]
  | g i =>
    rw [earlier, Slot.split_decl, Slot.decl_succ, Slot.cons_succ, earlier, Slot.split_decl]

private theorem liftEnv {s : Subst (d+k) (d+n)} {j : Fin d}
    (he : ∀ i, earlier j i = true → Uses p (s i)) :
    ∀ i, earlier (k := k+1) j i = true → Uses (n := n+1) p (Subst.lift s i) := by
  intro i hi
  cases i using Fin.cases with
  | zero => exact fresh
  | succ i =>
    rw [← earlierCons] at hi
    exact wk (he i hi)

private theorem reply {k n x : Nat} {b : Bool} {ok : Fin (d+k) → Bool}
    {a : Term (d+k)} {r : Reply d b k} {j : Fin d} {s : Subst (d+k) (d+n)}
    {S g z : Term (d+n)}
    (h : position b x ok a = some r) (ha : Literal.inScope (earlier j) a = true)
    (he : ∀ i, earlier j i = true → Uses p (s i))
    (hs : Uses p S) (hg : Uses p g) (hz : Uses p z) :
    Uses p (replyType r s S) ∧ Uses p (replyAction r s g z) := by
  cases a with
  | pi q a body =>
    rw [position] at h
    split at h <;> try contradiction
    obtain ⟨tail,good,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Literal.inScope, earlierCons, Bool.and_eq_true] at ha
    have hd := (Within.scope ha.1).subst he
    have ht := reply (n := n+1) good ha.2 (liftEnv he) (wk hs) (wk hg)
      ((Uses.app (q := q)).mpr ⟨wk hz,fresh⟩)
    exact ⟨(under (q := q) hd ht.1).1,(under (q := q) hd ht.2).2⟩
  | var i =>
    cases b <;> rw [position] at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨hs,hg,hz⟩
  | app q f i =>
    rw [position.eq_def] at h
    split at h <;> try contradiction
    cases b <;> try contradiction
    dsimp only at h
    split at h <;> try contradiction
    cases h
    rename_i shape _
    cases shape
    have hi := (Within.scope (x := i) (p := earlier j)
      (Bool.and_eq_true_iff.mp ha).2).subst he
    exact ⟨⟨hs,hi⟩,⟨hg,hi⟩,hz⟩
  | _ => rw [position] at h <;> intros <;> contradiction
termination_by sizeOf a

private theorem row {b c : Bool} {x : Nat} {ok : Fin (d+k) → Bool}
    {fs : Fields d c k} {r : ResponseRow d c b k} {j : Fin d}
    {s : Subst (d+k) (d+n)} {S g ctor : Term (d+n)}
    (h : markFields b x ok fs = some r) (ha : fs.before j = true)
    (he : ∀ i, earlier j i = true → Uses p (s i))
    (hs : Uses p S) (hg : Uses p g) (hc : Uses p ctor) :
    Uses p (rowAction r s S g ctor) := by
  induction fs generalizing x n with
  | child => contradiction
  | result =>
    rw [markFields] at h
    split at h <;> cases h
    exact hc
  | field q a rest ih =>
    obtain ⟨hd,hr⟩ := Bool.and_eq_true_iff.mp ha
    rw [markFields] at h
    split at h
    · obtain ⟨tail,ht,rfl⟩ := Option.map_eq_some_iff.mp h
      have hb := ih (n := n+1) ht hr (liftEnv he) (wk hs) (wk hg)
        ((Uses.app (q := q)).mpr ⟨wk hc,fresh⟩)
      exact (under (q := q) ((Within.scope hd).subst he) hb).2
    · obtain ⟨r,hp,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨tail,ht,e⟩ := Option.bind_eq_some_iff.mp h
      cases e
      have ty := (reply hp hd he hs hg hc).1
      have mapped := (reply (n := n+1) (s := fun i => (s i).weaken) hp hd
        (fun i hi => wk (he i hi)) (wk hs) (wk hg) fresh).2
      have hb := ih (n := n+1) ht hr (liftEnv he) (wk hs) (wk hg)
        ((Uses.app (q := q)).mpr ⟨wk hc,mapped⟩)
      exact (under (q := q) ty hb).2

variable {l carrier : Nat} {indexed : Bool} {D T : Family d}
    {env : Subst (d+D.arity) (d+n)} {args : Dispatch.Args (d+n)}
    {S g f y : Term (d+n)}

private theorem methodsAux {cs : List D.Ctor} {ts : List T.Ctor}
    (he : ∀ i, earlier D.key.level i = true → Uses p (env i))
    (ha : ∀ a ∈ cs, a.fields.before D.key.level = true)
    (ht : ∀ t ∈ ts, p t.key.level) (hx : ∀ a ∈ args, Uses p a.2)
    (hs : Uses p S) (hg : Uses p g) (hf : Uses p f)
    (h : methodActions indexed carrier D T env args S g cs ts f = some y) :
    Uses p y := by
  induction cs generalizing ts f with
  | nil =>
    cases ts <;> cases h
    exact hf
  | cons a cs ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      rw [methodActions] at h
      obtain ⟨r,hm,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,hr⟩ := Option.bind_eq_some_iff.mp hm
      have hc := Uses.args.mpr ⟨Uses.decl.mpr (ht t (.head _)), hx⟩
      exact ih (f := .app .one f (rowAction r env S g (Dispatch.applyArgs t.key.term args)))
        (fun a m => ha a (.tail _ m)) (fun t m => ht t (.tail _ m))
        (hf := ⟨hf,row hr (ha a (.head _)) he hs hg hc⟩) h

/-- Every generated method stays in the given prefix, even when the
source and target families occupy different declaration slots. -/
theorem methods
    (he : ∀ i, earlier D.key.level i = true → Uses (fun j : Fin d => j.val < l) (env i))
    (ha : D.annotations = true) (_hd : D.key.level.val < l)
    (ht : ∀ t ∈ T.ctors, t.key.level.val < l)
    (hx : ∀ a ∈ args, Uses (fun j : Fin d => j.val < l) a.2)
    (hs : Uses (fun j : Fin d => j.val < l) S)
    (hg : Uses (fun j : Fin d => j.val < l) g)
    (hf : Uses (fun j : Fin d => j.val < l) f)
    (h : methodActions indexed carrier D T env args S g D.ctors T.ctors f = some y) :
    Uses (fun j : Fin d => j.val < l) y :=
  methodsAux he (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ha).2) ht hx hs hg hf h

end Linea.Core.Mixed.ArmScope
