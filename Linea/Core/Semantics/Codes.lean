import Linea.Core.Semantics.Operations

/-! GraphCode describes a family value by its constructor and fields.
Use decode to unpack membership and inductionOn to descend to children. -/
namespace Linea.Core.Semantics

namespace GraphCode
open Operations
open Domain (D Cont H Val push atom node emp L R lam app numeral foldD condD fixD Vary)

variable {d n l : Nat} {b : Bool}

def index : Index d b n → Val (d+n) → D
  | .none, _ => atom .refl
  | .atTerm t, e => den t e

def Ordinary (l : Nat) {n : Nat} : Fields d b n → Val (d+n) → Prop
  | .result _, _ => True
  | .field _ a fs, e => H (den a e) (atom (.u l)) ∧
      ∀ x, H x (den a e) → Ordinary l fs (push e x)
  | .child _ _ fs, e => ∀ x, Ordinary l fs (push e x)

def Small (l : Nat) (cs : List (Constructor d b n)) (e : Val (d+n)) :=
  ∀ c ∈ cs, Ordinary l c.fields e

def Args (C : D → D → Prop) {n : Nat} : Fields d b n → Val (d+n) → D → D → Prop
  | .result j, e, i, p => i = index j e ∧ p = atom .refl
  | .field _ a fs, e, i, p =>
      ∃ x q, H x (den a e) ∧ Args C fs (push e x) i q ∧ p = pair x q
  | .child _ j fs, e, i, p =>
      ∃ x q, C (index j e) x ∧ Args C fs (push e x) i q ∧ p = pair x q

def sigma (a : D) (f : D → D) := node .sig a (lam f)

def ltCode (x k : D) :=
  node .eq (condD .s .z (foldD k (fun _ z => L z) x) (atom .refl) emp) (atom .refl)

def sized (r : D) (guard : D → D) (i : D) :=
  sigma (atom .nat) fun k => sigma (guard k) fun _ => app (app r k) i

def telescope (C : D → D) (k i : D) {n : Nat} :
    Fields d b n → Val (d+n) → D → D
  | .result j, e, s => node .eq (pair i s) (pair (index j e) k)
  | .field _ a fs, e, s => sigma (den a e) fun x => telescope C k i fs (push e x) s
  | .child _ j fs, e, s => sigma (C (index j e)) fun x =>
      telescope C k i fs (push e x) (plus s (L x))

def layer (C : D → D) (k i : D) (e : Val (d+n)) : List (Constructor d b n) → D
  | [] => node .eq emp (atom .refl)
  | c :: cs => sigma (atom .bit) fun t => condD (.lit false) (.lit true) t
      (telescope C k i c.fields e (numeral 1)) (layer C k i e cs)

def payload (cs : List (Constructor d b n)) (e : Val (d+n)) :=
  fixD fun r => lam fun k => lam fun i => layer (sized r (fun x => ltCode x k)) k i e cs

def code (cs : List (Constructor d b n)) (e : Val (d+n)) (i : D) :=
  sized (payload cs e) (fun _ => node .eq emp emp) i

abbrev Members (cs : List (Constructor d b n)) (e : Val (d+n)) (i x : D) :=
  H x (code cs e i)

structure Laws : Prop where
  codeCont {d n : Nat} {b : Bool} (cs : List (Constructor d b n))
      {e : D → Val (d+n)} {i : D → D} (he : Vary e) (hi : Cont i) :
      Cont (fun x => code cs (e x) (i x))
  codeU {d n l : Nat} {b : Bool} {cs : List (Constructor d b n)} {e : Val (d+n)}
      (h : Small l cs e) (i : D) : H (code cs e i) (atom (.u l))
  decode {d n l : Nat} {b : Bool} {cs : List (Constructor d b n)} {e : Val (d+n)}
      (h : Small l cs e) (i w : D) : H w (code cs e i) ↔
      ∃ (c : Constructor d b n) (j : Nat) (p : D), cs[j]? = some c ∧
        Args (Members cs e) c.fields e i p ∧ w = make c.fields j p
  inductionOn {d n l : Nat} {b : Bool} {cs : List (Constructor d b n)} {e : Val (d+n)}
      (h : Small l cs e) (P : D → D → Prop)
      (step : ∀ (c : Constructor d b n) (j : Nat) (i p : D), cs[j]? = some c →
        Args (fun a x => Members cs e a x ∧ P a x) c.fields e i p → P i (make c.fields j p))
      (i w : D) (hw : H w (code cs e i)) : P i w

end GraphCode

namespace GraphCode
open Operations
open Domain (D Cont H Val push atom node emp L R lam app numeral foldD condD fixD Vary
  pathH natH bitH enter sigH beta node_eq injectiveNum)

variable {d n l : Nat} {b : Bool} {cs : List (Constructor d b n)} {e : Val (d+n)}
  {i k x y a w r : D} {f : D → D}

theorem indexCont (j : Index d b n) {ρ : D → Val (d+n)} (h : Vary ρ) :
    Cont fun x => index j (ρ x) := by
  cases j with
  | none => exact .cst _
  | atTerm t => exact cont t h

theorem ltCont {x k : D → D} (hx : Cont x) (hk : Cont k) :
    Cont fun v => ltCode (x v) (k v) :=
  .mk _ (.cond _ _ (Cont.fold (d := fun _ _ z => L z) hk (fun _ _ => .cst _) hx)
    (.cst _) (.cst _)) (.cst _)

theorem sizedCont {r i : D → D} {g : D → D → D} (hr : Cont r)
    (hg : ∀ k, Cont fun v => g v k) (hi : Cont i) :
    Cont fun v => sized (r v) (g v) (i v) :=
  .mk _ (.cst _) (.abs fun k => .mk _ (hg k) (.abs fun _ => (hr.ap (.cst _)).ap hi))

def FamilyCont (C : D → D → D) := ∀ {i : D → D}, Cont i → Cont fun v => C v (i v)

theorem telCont {C : D → D → D} {k i s : D → D} {ρ : D → Val (d+n)}
    (fs : Fields d b n) (hc : FamilyCont C) (hk : Cont k) (hi : Cont i)
    (he : Vary ρ) (hs : Cont s) :
    Cont fun v => telescope (C v) (k v) (i v) fs (ρ v) (s v) := by
  induction fs generalizing s with
  | result j => exact .mk _ (.mk _ hi hs) (.mk _ (indexCont j he) hk)
  | field _ a _ ih =>
    exact .mk _ (cont a he) (.abs fun _ => ih (he.more (.cst _)) hs)
  | child _ j _ ih =>
    exact .mk _ (hc (indexCont j he)) (.abs fun _ => ih (he.more (.cst _))
      (Cont.fold (d := fun _ _ z => node .s z emp) hs (fun _ _ => .cst _) (.cst _)))

theorem layerCont {C : D → D → D} {k i : D → D} {ρ : D → Val (d+n)}
    (ts : List (Constructor d b n)) (hc : FamilyCont C) (hk : Cont k) (hi : Cont i)
    (he : Vary ρ) :
    Cont fun v => layer (C v) (k v) (i v) (ρ v) ts := by
  induction ts with
  | nil => exact .cst _
  | cons c _ ih => exact .mk _ (.cst _) (.abs fun _ => .cond _ _ (.cst _)
      (telCont c.fields hc hk hi he (.cst _)) ih)

def body (ts : List (Constructor d b n)) (ρ : Val (d+n)) (r k i : D) :=
  layer (sized r (fun x => ltCode x k)) k i ρ ts

theorem bodyCont {r k i : D → D} {ρ : D → Val (d+n)}
    (ts : List (Constructor d b n)) (he : Vary ρ) (hr : Cont r) (hk : Cont k) (hi : Cont i) :
    Cont fun v => body ts (ρ v) (r v) (k v) (i v) :=
  layerCont (C := fun v => sized (r v) (fun x => ltCode x (k v))) ts
    (fun hx => sizedCont hr (fun _ => ltCont (.cst _) hk) hx) hk hi he

theorem codeCont (cs : List (Constructor d b n))
    {e : D → Val (d+n)} {i : D → D} (he : Vary e) (hi : Cont i) :
    Cont (fun x => code cs (e x) (i x)) := by
  have h : Cont (fun x => Domain.diag (fun r => lam fun k => lam (body cs (e x) r k))) :=
    .abs fun _ => .abs fun _ => .abs fun _ => bodyCont cs he (.cst _) (.cst _) (.cst _)
  exact sizedCont (g := fun _ _ => node .eq emp emp) (h.ap h) (fun _ => .cst _) hi

def kids (r k : D) := sized r (fun x => ltCode x k)

theorem payloadEq (ts : List (Constructor d b n)) (ρ : Val (d+n)) (k i : D) :
    app (app (payload ts ρ) k) i = layer (kids (payload ts ρ) k) k i ρ ts := by
  let step := fun r => lam fun a => lam (body ts ρ r a)
  have h : payload ts ρ = step (payload ts ρ) :=
    beta (f := fun u => step (app u u))
      (.abs fun _ => .abs fun _ => bodyCont ts (.cst _) (Cont.id.ap .id) (.cst _) (.cst _))
      (Domain.diag step)
  refine (congrArg (fun u => app (app u k) i) h).trans ?_
  unfold step
  rw [beta (f := fun a => lam (body ts ρ (payload ts ρ) a))
    (.abs fun _ => bodyCont ts (.cst _) (.cst _) .id (.cst _))]
  exact beta (f := body ts ρ (payload ts ρ) k)
    (bodyCont ts (.cst _) (.cst _) (.cst _) .id) i

theorem sigmaU (ha : H a (atom (.u l))) (hc : Cont f)
    (h : ∀ x, H x a → H (f x) (atom (.u l))) : H (sigma a f) (atom (.u l)) :=
  enter (.sig (C := Domain.fam (lam f)) rfl ha.graph fun x hx => by
    unfold Domain.fam
    rw [beta hc]
    exact (h x hx).graph)

theorem sigmaH (h : H (sigma a f) (atom (.u l))) (hc : Cont f) :
    H w (sigma a f) ↔ ∃ x y, H x a ∧ H y (f x) ∧ w = pair x y := by
  simpa only [Domain.S, Domain.dom, Domain.fam, beta hc, sigma, pair] using
    (sigH (t := w) (a := a) (b := lam f) h)

theorem numeralH (j : Nat) : H (numeral j) (atom .nat) := by
  apply natH.mpr
  induction j with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem plusNum (s j : Nat) : plus (numeral s) (numeral j) = numeral (s+j) := by
  have h : Domain.Bi (fun _ z => node .s z emp) := fun _ p => .mk _ p (.cst _)
  unfold plus
  induction j with
  | zero => exact Domain.fold_z h
  | succ j ih => rw [numeral, Domain.fold_s h, ih]; rfl

def drop (j : Nat) (k : D) := foldD k (fun _ z => L z) (numeral j)

theorem dropZero (a : D) : drop 0 a = a :=
  Domain.fold_z (d := fun _ z => L z) (fun _ p => p.l)

theorem dropSucc (j : Nat) (a : D) : drop (j+1) a = L (drop j a) :=
  Domain.fold_s (d := fun _ z => L z) (fun _ p => p.l)

theorem dropRight (j : Nat) (a : D) : drop (j+1) a = drop j (L a) := by
  induction j with
  | zero => rw [dropSucc, dropZero, dropZero]
  | succ _ ih => rw [dropSucc, ih, ← dropSucc]

theorem dropEmpty (j : Nat) : drop j emp = emp := by
  induction j with
  | zero => exact dropZero _
  | succ j ih => rw [dropSucc, ih]; rfl

theorem dropMark (j m : Nat) : drop j (numeral m) (.mark .s) ↔ j < m := by
  induction j generalizing m with
  | zero =>
    rw [dropZero]
    cases m <;> simp [numeral, atom, node]
  | succ j ih =>
    rw [dropRight]
    cases m with
    | zero =>
      change drop j emp _ ↔ _
      rw [dropEmpty]
      simp [emp]
    | succ m => exact (ih m).trans Nat.succ_lt_succ_iff.symm

theorem ltH (j m : Nat) :
    H x (ltCode (numeral j) (numeral m)) ↔ j < m ∧ x = atom .refl := by
  rw [ltCode, pathH, Domain.I]
  change (condD .s .z (drop j (numeral m)) _ _ = _ ∧ _) ↔ _
  constructor
  · rintro ⟨h,hx⟩
    have hh := (congrFun h (.mark .refl)).mpr (show atom .refl (.mark .refl) from rfl)
    exact ⟨(dropMark j m).mp (hh.elim And.left (fun h => False.elim h.2)),hx⟩
  · rintro ⟨h,hx⟩
    refine ⟨?_,hx⟩
    funext t
    simp [condD, (dropMark j m).mpr h, emp]

theorem branchFalse (a b : D) :
    condD (.lit false) (.lit true) (atom (.lit false)) a b = a := by
  funext t
  simp [condD, atom, node]

theorem branchTrue (a b : D) :
    condD (.lit false) (.lit true) (atom (.lit true)) a b = b := by
  funext t
  simp [condD, atom, node]

theorem sizedU {g : D → D} (hc : Cont g) (hg : ∀ j, H (g (numeral j)) (atom (.u l)))
    (hp : ∀ j z, H z (g (numeral j)) → H (app (app r (numeral j)) i) (atom (.u l))) :
    H (sized r g i) (atom (.u l)) := by
  refine sigmaU (enter (.nat rfl))
    (.mk _ hc (.abs fun _ => ((Cont.cst _).ap .id).ap (.cst _))) ?_
  intro m hm
  obtain ⟨j,rfl⟩ := (natH.mp hm).repr
  exact sigmaU (hg j) (.cst _) (hp j)

theorem sizedH {g : D → D} (hc : Cont g) (hg : ∀ j, H (g (numeral j)) (atom (.u l)))
    (hp : ∀ j z, H z (g (numeral j)) → H (app (app r (numeral j)) i) (atom (.u l))) :
    H w (sized r g i) ↔ ∃ j z p, H z (g (numeral j)) ∧
      H p (app (app r (numeral j)) i) ∧ w = pair (numeral j) (pair z p) := by
  rw [sized, sigmaH (sizedU hc hg hp)
    (.mk _ hc (.abs fun _ => ((Cont.cst _).ap .id).ap (.cst _)))]
  constructor
  · rintro ⟨m,y,hm,hy,rfl⟩
    obtain ⟨j,rfl⟩ := (natH.mp hm).repr
    obtain ⟨z,p,hz,hp',rfl⟩ :=
      (sigmaH (sigmaU (hg j) (.cst _) (hp j)) (.cst _)).mp hy
    exact ⟨j,z,p,hz,hp',rfl⟩
  · rintro ⟨j,z,p,hz,hp',rfl⟩
    exact ⟨_,_,numeralH j,(sigmaH (sigmaU (hg j) (.cst _) (hp j)) (.cst _)).mpr
      ⟨z,p,hz,hp',rfl⟩,rfl⟩

theorem telU {fs : Fields d b n} {C : D → D} (hc : Cont C)
    (hu : ∀ j, H (C j) (atom (.u l))) (ho : Ordinary l fs e) (k i s : D) :
    H (telescope C k i fs e s) (atom (.u l)) := by
  induction fs generalizing s with
  | result j => exact enter (.eqty rfl)
  | field g a fs ih =>
    refine sigmaU ho.1 (telCont (C := fun _ => C) fs (fun h => comp hc h)
      (.cst _) (.cst _) ((Vary.cst e).more .id) (.cst _)) ?_
    exact fun x hx => ih (ho.2 x hx) _
  | child g j fs ih =>
    refine sigmaU (hu _) (telCont (C := fun _ => C) fs (fun h => comp hc h)
      (.cst _) (.cst _) ((Vary.cst e).more .id)
      (Cont.fold (d := fun _ _ z => node .s z emp) (.cst _) (fun _ _ => .cst _) Cont.id.l)) ?_
    exact fun x _ => ih (ho x) _

theorem layerU {C : D → D} (hc : Cont C) (hu : ∀ j, H (C j) (atom (.u l)))
    (h : Small l cs e) (k i : D) : H (layer C k i e cs) (atom (.u l)) := by
  induction cs with
  | nil => exact enter (.eqty rfl)
  | cons c cs ih =>
    refine sigmaU (enter (.bit rfl)) (.cond _ _ .id (.cst _) (.cst _)) ?_
    intro t ht
    obtain ⟨v,rfl⟩ := bitH.mp ht
    cases v
    · rw [branchFalse]
      exact telU hc hu (h c (by simp)) _ _ _
    · rw [branchTrue]
      exact ih fun a ha => h a (by simp [ha])

theorem kidsCont (r k : D) : Cont (kids r k) :=
  sizedCont (g := fun _ x => ltCode x k) (.cst _) (fun _ => .cst _) .id

theorem payloadU (h : Small l cs e) (m : Nat) (i : D) :
    H (app (app (payload cs e) (numeral m)) i) (atom (.u l)) := by
  induction m using Nat.strongRecOn generalizing i with
  | ind m ih =>
    rw [payloadEq]
    refine layerU (kidsCont _ _) ?_ h _ _
    intro j
    refine sizedU (ltCont .id (.cst _)) (fun _ => enter (.eqty rfl)) ?_
    exact fun n _ hn => ih n ((ltH n m).mp hn).1 j

theorem codeU (h : Small l cs e) (i : D) : H (code cs e i) (atom (.u l)) :=
  sizedU (.cst _) (fun _ => enter (.eqty rfl)) (fun j _ _ => payloadU h j i)

theorem kidsU (h : Small l cs e) (m : Nat) (i : D) :
    H (kids (payload cs e) (numeral m) i) (atom (.u l)) :=
  sizedU (ltCont .id (.cst _)) (fun _ => enter (.eqty rfl)) (fun j _ _ => payloadU h j i)

def box (j : Nat) (p : D) := pair (numeral j) (pair (atom .refl) p)

theorem fullH (h : Small l cs e) (i w : D) :
    H w (code cs e i) ↔ ∃ j p, H p (app (app (payload cs e) (numeral j)) i) ∧ w = box j p := by
  rw [code, sizedH (.cst _) (fun _ => enter (.eqty rfl)) (fun j _ _ => payloadU h j i)]
  constructor
  · rintro ⟨j,z,p,hz,hp,rfl⟩
    obtain ⟨_,rfl⟩ := pathH.mp hz
    exact ⟨j,p,hp,rfl⟩
  · rintro ⟨j,p,hp,rfl⟩
    exact ⟨j,_,p,pathH.mpr ⟨rfl,rfl⟩,hp,rfl⟩

theorem kidsH (h : Small l cs e) (m : Nat) (i w : D) :
    H w (kids (payload cs e) (numeral m) i) ↔
    Members cs e i w ∧ ∃ j, j < m ∧ L w = numeral j := by
  rw [kids, sizedH (ltCont .id (.cst _)) (fun _ => enter (.eqty rfl))
    (fun j _ _ => payloadU h j i)]
  constructor
  · rintro ⟨j,z,p,hz,hp,rfl⟩
    obtain ⟨lt,rfl⟩ := (ltH j m).mp hz
    exact ⟨(fullH h i _).mpr ⟨j,p,hp,rfl⟩,j,lt,rfl⟩
  · rintro ⟨hw,j,lt,hj⟩
    obtain ⟨n,p,hp,rfl⟩ := (fullH h i _).mp hw
    have eq : n = j := injectiveNum hj
    subst n
    exact ⟨j,_,p,(ltH j m).mpr ⟨lt,rfl⟩,hp,rfl⟩

theorem telH {fs : Fields d b n} {C : D → D} (hc : Cont C)
    (hu : ∀ j, H (C j) (atom (.u l))) (ho : Ordinary l fs e) (k i s p : D) :
    H p (telescope C k i fs e s) ↔
      Args (fun j x => H x (C j)) fs e i p ∧ count fs p s = k := by
  induction fs generalizing p s with
  | result j =>
    simp only [telescope, pathH, Domain.I, pair, node_eq, Args, count, true_and]
    exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩, fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩
  | field g a fs ih =>
    rw [telescope, sigmaH (telU hc hu ho k i s)
      (telCont (C := fun _ => C) fs (fun h => comp hc h)
      (.cst _) (.cst _) ((Vary.cst e).more .id) (.cst _)), Args]
    constructor
    · rintro ⟨x,q,hx,hq,rfl⟩
      obtain ⟨a',eq⟩ := (ih (ho.2 x hx) _ _).mp hq
      exact ⟨⟨x,q,hx,a',rfl⟩,eq⟩
    · rintro ⟨⟨x,q,hx,hq,rfl⟩,eq⟩
      exact ⟨x,q,hx,(ih (ho.2 x hx) _ _).mpr ⟨hq,eq⟩,rfl⟩
  | child g j fs ih =>
    rw [telescope, sigmaH (telU hc hu ho k i s)
      (telCont (C := fun _ => C) fs (fun h => comp hc h)
      (.cst _) (.cst _) ((Vary.cst e).more .id)
      (Cont.fold (d := fun _ _ z => node .s z emp) (.cst _) (fun _ _ => .cst _) Cont.id.l)), Args]
    constructor
    · rintro ⟨x,q,hx,hq,rfl⟩
      obtain ⟨a',eq⟩ := (ih (ho x) _ _).mp hq
      exact ⟨⟨x,q,hx,a',rfl⟩,eq⟩
    · rintro ⟨⟨x,q,hx,hq,rfl⟩,eq⟩
      exact ⟨x,q,hx,(ih (ho x) _ _).mpr ⟨hq,eq⟩,rfl⟩

theorem layerH {C : D → D} (hc : Cont C) (hu : ∀ j, H (C j) (atom (.u l)))
    (h : Small l cs e) (k i w : D) :
    H w (layer C k i e cs) ↔
      ∃ (c : Constructor d b n) (j : Nat) (p : D), cs[j]? = some c ∧
        Args (fun u x => H x (C u)) c.fields e i p ∧
        count c.fields p (numeral 1) = k ∧ w = tag j p := by
  induction cs generalizing w with
  | nil =>
    constructor
    · intro hw
      exact False.elim ((congrFun (pathH.mp hw).1 (.mark .refl)).mpr rfl)
    · rintro ⟨_,j,_,hj,_⟩
      simp at hj
  | cons c cs ih =>
    have ho := h c (by simp)
    have ht : Small l cs e := fun a ha => h a (by simp [ha])
    rw [layer, sigmaH (layerU hc hu h k i) (.cond _ _ .id (.cst _) (.cst _))]
    constructor
    · rintro ⟨t,q,ht',hq,rfl⟩
      obtain ⟨v,rfl⟩ := bitH.mp ht'
      cases v
      · rw [branchFalse] at hq
        obtain ⟨ha,eq⟩ := (telH hc hu ho _ _ _ _).mp hq
        exact ⟨c,0,q,rfl,ha,eq,rfl⟩
      · rw [branchTrue] at hq
        obtain ⟨a,j,p,hj,ha,eq,rfl⟩ := (ih ht _).mp hq
        exact ⟨a,j+1,p,hj,ha,eq,rfl⟩
    · rintro ⟨a,j,p,hj,ha,eq,rfl⟩
      cases j with
      | zero =>
        change some c = some a at hj
        cases hj
        exact ⟨_,_,bitH.mpr ⟨false,rfl⟩, by
          rw [branchFalse]
          exact (telH hc hu ho _ _ _ _).mpr ⟨ha,eq⟩,rfl⟩
      | succ j =>
        exact ⟨_,_,bitH.mpr ⟨true,rfl⟩, by
          rw [branchTrue]
          exact (ih ht _).mpr ⟨a,j,p,hj,ha,eq,rfl⟩,rfl⟩

theorem Args.map {C E : D → D → Prop} {fs : Fields d b n} {i p : D}
    (ha : Args C fs e i p) (f : ∀ a x, C a x → E a x) : Args E fs e i p := by
  induction fs generalizing p with
  | result j => exact ha
  | field _ _ _ ih =>
    obtain ⟨x,q,hx,hq,rfl⟩ := ha
    exact ⟨x,q,hx,ih hq,rfl⟩
  | child _ _ _ ih =>
    obtain ⟨x,q,hx,hq,rfl⟩ := ha
    exact ⟨x,q,f _ _ hx,ih hq,rfl⟩

abbrev Under (cs : List (Constructor d b n)) (e : Val (d+n)) (k : Nat) (i x : D) :=
  H x (kids (payload cs e) (numeral k) i)

theorem boundedArgs (h : Small l cs e) {m : Nat} {fs : Fields d b m} {ρ : Val (d+m)}
    {i p : D} (ha : Args (Members cs e) fs ρ i p) (s : Nat) (hs : 0 < s) :
    ∃ k, s ≤ k ∧ count fs p (numeral s) = numeral k ∧ Args (Under cs e k) fs ρ i p := by
  induction fs generalizing p s with
  | result j => exact ⟨s,Nat.le_refl _,rfl,ha⟩
  | field g a fs ih =>
    obtain ⟨x,q,hx,hq,rfl⟩ := ha
    obtain ⟨k,le,eq,hk⟩ := ih hq s hs
    exact ⟨k,le,eq,x,q,hx,hk,rfl⟩
  | child g j fs ih =>
    obtain ⟨x,q,hx,hq,rfl⟩ := ha
    obtain ⟨u,m,_,ex⟩ := (fullH h _ _).mp hx
    have left : L x = numeral u := by rw [ex]; rfl
    obtain ⟨k,le,eq,hk⟩ := ih hq (s+u) (by omega)
    refine ⟨k,by omega,?_,x,q,(kidsH h _ _ _).mpr ⟨hx,u,by omega,left⟩,hk,rfl⟩
    change count fs q (plus (numeral s) (L x)) = _
    rw [left, plusNum]
    exact eq

theorem boundedDecode (h : Small l cs e) (i w : D) :
    H w (code cs e i) ↔
      ∃ (c : Constructor d b n) (j : Nat) (p : D) (k : Nat), cs[j]? = some c ∧
        Args (Under cs e k) c.fields e i p ∧ L w = numeral k ∧ w = make c.fields j p := by
  rw [fullH h]
  constructor
  · rintro ⟨k,t,ht,rfl⟩
    rw [payloadEq] at ht
    obtain ⟨c,j,p,hj,ha,eq,rfl⟩ := (layerH (kidsCont _ _) (kidsU h k) h _ _ _).mp ht
    refine ⟨c,j,p,k,hj,ha,rfl,?_⟩
    change box k _ = pair (count c.fields p (numeral 1)) _
    rw [eq]
    rfl
  · rintro ⟨c,j,p,k,hj,ha,eq,rfl⟩
    refine ⟨k,tag j p,?_,?_⟩
    · rw [payloadEq]
      exact (layerH (kidsCont _ _) (kidsU h k) h _ _ _).mpr ⟨c,j,p,hj,ha,eq,rfl⟩
    · change count c.fields p (numeral 1) = numeral k at eq
      change pair (count c.fields p (numeral 1)) _ = box k _
      rw [eq]
      rfl

theorem decode (h : Small l cs e) (i w : D) : H w (code cs e i) ↔
    ∃ (c : Constructor d b n) (j : Nat) (p : D), cs[j]? = some c ∧
      Args (Members cs e) c.fields e i p ∧ w = make c.fields j p := by
  rw [boundedDecode h]
  constructor
  · rintro ⟨c,j,p,k,hj,ha,_,eq⟩
    exact ⟨c,j,p,hj,ha.map (fun a x hx => ((kidsH h k a x).mp hx).1),eq⟩
  · rintro ⟨c,j,p,hj,ha,rfl⟩
    obtain ⟨k,_,eq,hk⟩ := boundedArgs h ha 1 (by decide)
    exact ⟨c,j,p,k,hj,hk,eq,rfl⟩

theorem inductionOn (h : Small l cs e) (P : D → D → Prop)
    (step : ∀ (c : Constructor d b n) (j : Nat) (i p : D), cs[j]? = some c →
      Args (fun a x => Members cs e a x ∧ P a x) c.fields e i p → P i (make c.fields j p))
    (i w : D) (hw : H w (code cs e i)) : P i w := by
  have aux (k : Nat) (a x : D) (hx : H x (code cs e a)) (eq : L x = numeral k) : P a x := by
    induction k using Nat.strongRecOn generalizing a x with
    | ind k ih =>
      obtain ⟨c,j,p,m,hj,ha,hm,ex⟩ := (boundedDecode h a x).mp hx
      have em : m = k := injectiveNum (hm.symm.trans eq)
      subst m
      rw [ex]
      refine step c j a p hj (ha.map ?_)
      intro u y hy
      obtain ⟨hy',n,lt,hn⟩ := (kidsH h k u y).mp hy
      exact ⟨hy',ih n lt u y hy' hn⟩
  obtain ⟨k,p,_,eq⟩ := (fullH h i w).mp hw
  exact aux k i w hw (by rw [eq]; rfl)

theorem laws : Laws := ⟨codeCont,codeU,decode,inductionOn⟩

end GraphCode

end Linea.Core.Semantics
