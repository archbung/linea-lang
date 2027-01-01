import Linea.Core.Confluence
import Linea.Core.Transport

/-! Recover the type of a declaration spine through arbitrary conversions.
Regularity supplies the universe premise of each cast. -/
namespace Linea.Core
open Dispatch
variable {d n : Nat} {ds : Families d} {Γ : Context (d+n)}
  {a c x f t A : Term (d+n)} {b : Term (d+(n+1))} {q : Grade}

/-- Lookups in an extended telescope are the original entries weakened
past the locals. State this for any map fixing every declaration. -/
structure Ready (ds : Families d) (Γ : Context (d+n)) : Prop where
  load : ds.load = true
  valid : Formed ds Γ
  lookup : ∀ {key U}, (key,U) ∈ ds.entries → ∀ {s : Subst (d+0) (d+n)}, Fixed s →
    Γ (Slot.decl key.level) = U.subst s

theorem Ready.push (w : Ready ds Γ) {i} (h : Typed ds Γ a (.univ i)) :
    Ready ds (n := n+1) (Context.push Γ a) := by
  refine ⟨w.load,w.valid.push h,?_⟩
  intro key U mem s p
  let r := Subst.ofLocals (n := 0) (m := n) (Nat.le_refl d) Fin.elim0
  have k : Fixed r := Subst.preserves_ofLocals _ _
  rw [Slot.decl_succ,Context.push,Slot.cons_succ,w.lookup mem k,Term.weaken,Term.rename_subst]
  congr 1
  funext i
  cases i using Slot.cases (d := d) (n := 0) with
  | l i => exact Fin.elim0 i
  | g i => simp only [k i,p i,Fin.castLE_refl,Term.rename,Slot.decl_succ]

theorem Locals.Valid.ready {l : Locals d n} (v : l.Valid ds.signature (Conv ds))
    (ok : ds.load = true) : Ready ds (l.context ds.signature) := by
  induction l with
  | empty =>
    refine ⟨ok,Families.formed ok _,?_⟩
    intro key U mem s p
    have e : s = Term.var := by
      funext i
      cases i using Slot.cases (d := d) (n := 0) with
      | l i => exact Fin.elim0 i
      | g i => exact p i
    rw [e,Term.subst_var]
    exact Families.entry ok mem
  | push _ _ ih =>
    obtain ⟨v,_,h⟩ := v
    exact (ih v).push h

theorem HasType.pi_inv (h : Typed ds Γ (.pi q a b) A) :
    ∃ i j, Typed ds Γ a (.univ i) ∧ Typed ds (n := n+1) (Context.push Γ a) b (.univ j) := by
  generalize e : Term.pi q a b = t at h
  induction h with
  | conv _ _ _ ih _ => exact ih e
  | pi ha hb _ _ => cases e; exact ⟨_,_,ha,hb⟩
  | _ => cases e

theorem HasType.app_inv (h : Typed ds Γ (.app q f x) A) :
    ∃ a b, Typed ds Γ f (.pi q a b) ∧ Typed ds Γ x a ∧ Conv ds (b.instantiate x) A := by
  generalize e : Term.app q f x = t at h
  induction h with
  | conv _ _ k ih _ =>
    obtain ⟨_,_,hf,hx,r⟩ := ih e
    exact ⟨_,_,hf,hx,r.trans k⟩
  | app _ _ hf hx _ _ _ _ => cases e; exact ⟨_,_,hf,hx,.refl _⟩
  | _ => cases e

theorem HasType.lam_inv (h : Typed ds Γ (.lam q a b) A) :
    ∃ e i, Typed ds Γ a (.univ i) ∧ Typed ds (n := n+1) (Context.push Γ a) b e ∧
      Conv ds (.pi q a e) A := by
  generalize k : Term.lam q a b = t at h
  induction h with
  | conv _ _ r ih _ =>
    obtain ⟨_,_,ha,ht,e⟩ := ih k
    exact ⟨_,_,ha,ht,e.trans r⟩
  | lam ha _ ht _ _ _ => cases k; exact ⟨_,_,ha,ht,.refl _⟩
  | _ => cases k

theorem HasType.var_inv {i} (h : Typed ds Γ (.var i) A) : Conv ds (Γ i) A := by
  generalize k : Term.var i = t at h
  induction h with
  | conv _ _ r ih _ => exact (ih k).trans r
  | var => cases k; exact .refl _
  | _ => cases k

theorem Ready.apply (w : Ready ds Γ) (hf : Typed ds Γ f (.pi q a b))
    (hx : Typed ds Γ x c) (r : Conv ds c a) : Typed ds Γ (.app q f x) (b.instantiate x) := by
  obtain ⟨_,p⟩ := hf.regular w.valid
  obtain ⟨_,_,ha,hb⟩ := p.pi_inv
  exact .app ha hb hf (.conv hx ha r)

structure Principal (ds : Families d) (Γ : Context (d+n)) (f A : Term (d+n)) : Prop where
  ty : Typed ds Γ f A
  unique : ∀ {B}, Typed ds Γ f B → Conv ds A B

def Has (ds : Families d) (Γ : Context (d+n)) (f : Term (d+n)) := ∃ A, Typed ds Γ f A

theorem Has.fn (h : Has ds Γ (.app q f x)) : Has ds Γ f := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,_,hf,_⟩ := h.app_inv
  exact ⟨_,hf⟩

theorem Has.head {xs : Args (d+n)} (h : Has ds Γ (applyArgs f xs)) : Has ds Γ f := by
  induction xs generalizing f with
  | nil => exact h
  | cons p xs ih => exact (ih (f := .app p.1 f p.2) h).fn

theorem Principal.advance (w : Ready ds Γ) (p : Principal ds Γ f (.pi q a b))
    (h : Has ds Γ (.app q f x)) :
    Typed ds Γ x a ∧ Principal ds Γ (.app q f x) (b.instantiate x) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,_,hf,hx,_⟩ := h.app_inv
  obtain ⟨_,v⟩ := p.ty.regular w.valid
  obtain ⟨_,_,ha,_⟩ := v.pi_inv
  have e := (p.unique hf).pi_inj w.load
  have X := HasType.conv hx ha e.2.1.symm
  refine ⟨X,w.apply p.ty X (.refl _),?_⟩
  intro B k
  obtain ⟨_,_,hf,_,r⟩ := k.app_inv
  exact (((p.unique hf).pi_inj w.load).2.2.instantiate (.refl x)).trans r

theorem Ready.preserve (w : Ready ds Γ)
    (root : ∀ {k} {Δ : Context (d+k)} {u v B}, Ready ds Δ → Typed ds Δ u B →
      step ds u = some v → Typed ds Δ v B)
    (h : Typed ds Γ t A) (r : Step ds t x) : Typed ds Γ x A := by
  induction h with
  | conv _ B E ih _ => exact .conv (ih w r) B E
  | pi H K ih jh =>
    cases r with
    | root e => exact root w (.pi H K) e
    | piL e => exact .pi (ih w e) (K.rebase H (.red e))
    | piR e => exact .pi H (jh (w.push H) e)
  | lam H K T ih _ jh =>
    cases r with
    | root e => exact root w (.lam H K T) e
    | lamL e =>
      exact .conv (.lam (ih w e) (K.rebase H (.red e)) (T.rebase H (.red e)))
        (.pi H K) (.pi _ (.symm (.red e)) (.refl _))
    | lamR e => exact .lam H K (jh (w.push H) e)
  | app H K F X _ _ ih jh =>
    cases r with
    | root e => exact root w (.app H K F X) e
    | appL e => exact .app H K (ih w e) X
    | appR e =>
      exact .conv (.app H K F (jh w e)) (K.instantiate X)
        (Conv.instantiate (.refl _) (.symm (.red e)))
    | beta =>
      obtain ⟨_,_,hA,ht,E⟩ := F.lam_inv
      obtain ⟨_,ea,eb⟩ := E.pi_inj w.load
      exact .conv (ht.instantiate (.conv X hA ea.symm)) (K.instantiate X)
        (eb.instantiate (.refl _))
  | var => cases r with | root e => exact root w .var e
  | univ => cases r with | root e => exact root w .univ e

end Linea.Core
