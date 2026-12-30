import Linea.Core.Lookup
import Linea.Core.Semantics.Domain

namespace Linea.Core.Semantics

/-! Raw dispatch and typed terms in one graph valuation. The family codes
are inputs. The other slots are constructed directly from the declaration
table. The final theorem still requires a realizing environment. -/
namespace Operations
open Domain (D Cont L R app lam node atom emp beta condD fixD foldD Val push)

variable {d n m k : Nat} {b : Bool}

def den {n} : Term n → Val n → D
  | .var i, e => e i
  | .univ l, _ => atom (.u l)
  | .pi _ a u, e => node .pi (den a e) (lam fun x => den u (push e x))
  | .lam _ _ t, e => lam fun x => den t (push e x)
  | .app _ f x, e => app (den f e) (den x e)

theorem cont (t : Term n) {e : D → Val n} (h : Domain.Vary e) :
    Cont (fun x => den t (e x)) := by
  induction t with
  | var i => exact h i
  | univ => exact .cst _
  | pi _ _ _ ih jh => exact .mk _ (ih h) (.abs fun _ => jh (h.more (.cst _)))
  | lam _ _ _ _ jh => exact .abs fun _ => jh (h.more (.cst _))
  | app _ _ _ ih jh => exact (ih h).ap (jh h)

theorem rename (t : Term n) (s : Ren n m) (e : Val m) :
    den (t.rename s) e = den t (fun i => e (s i)) := by
  induction t generalizing m with
  | var | univ => rfl
  | app _ _ _ ih jh => rw [Term.rename,den,den,ih,jh]
  | pi _ _ _ ih jh | lam _ _ _ ih jh =>
    simp only [Term.rename,den,ih,jh]
    try apply congrArg (node .pi _)
    apply congrArg lam
    funext x
    congr 1
    funext i
    cases i using Fin.cases <;> rfl

theorem subst (t : Term n) (s : Subst n m) (e : Val m) :
    den (t.subst s) e = den t (fun i => den (s i) e) := by
  induction t generalizing m with
  | var | univ => rfl
  | app _ _ _ ih jh => rw [Term.subst,den,den,ih,jh]
  | pi _ _ _ ih jh | lam _ _ _ ih jh =>
    simp only [Term.subst,den,ih,jh]
    try apply congrArg (node .pi _)
    apply congrArg lam
    funext x
    congr 1
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact rename (s i) Fin.succ (push e x)

def pair := node .pair
def pack : List D → D
  | [] => atom .refl
  | x :: xs => pair x (pack xs)

def bundle : Nat → (D → D) → D
  | 0, f => f (atom .refl)
  | j+1, f => lam fun x => bundle j (fun v => f (pair x v))

theorem bundleCont (j : Nat) {f : D → D → D} (h : ∀ v, Cont (fun x => f x v)) :
    Cont (fun x => bundle j (f x)) := by
  induction j generalizing f with
  | zero => exact h _
  | succ j ih =>
    exact .abs fun y => ih (f := fun x v => f x (pair y v)) (fun _ => h _)

def feed (f : D) (xs : List D) := xs.foldl app f

theorem comp {f g : D → D} (h : Cont f) (k : Cont g) : Cont (fun x => f (g x)) := by
  simpa only [beta h] using (Cont.cst (lam f)).ap k

theorem bundled (xs : List D) {f : D → D} (h : Cont f) :
    feed (bundle xs.length f) xs = f (pack xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons y ys ih =>
    change feed (app (lam (fun x => bundle ys.length (fun v => f (pair x v)))) y) ys = _
    rw [beta (bundleCont _ (f := fun x v => f (pair x v)) (fun v => comp h (.mk _ .id (.cst v))))]
    exact ih (f := fun v => f (pair y v)) (comp h (.mk _ (.cst _) .id))

def discard : Nat → D → D
  | 0, x => x
  | n+1, x => lam fun _ => discard n x

theorem discardCont (i : Nat) {f : D → D} (h : Cont f) :
    Cont (fun x => discard i (f x)) := by
  induction i with
  | zero => exact h
  | succ _ ih => exact .abs fun _ => ih

theorem discarded (xs : List D) (f : D) :
    feed (discard xs.length f) xs = f := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    change feed (app (lam fun _ => discard ys.length f) y) ys = _
    rw [beta (.cst _),ih]

def plus (x y : D) := foldD x (fun _ z => node .s z emp) y

def count {k} : Fields d b k → D → D → D
  | .result _, _, s => s
  | .field _ _ fs, p, s => count fs (R p) s
  | .child _ _ fs, p, s => count fs (R p) (plus s (L (L p)))

theorem countCont (fs : Fields d b k) {p s : D → D} (hp : Cont p) (hs : Cont s) :
    Cont (fun v => count fs (p v) (s v)) := by
  induction fs generalizing p s with
  | result => exact hs
  | field _ _ _ ih => exact ih hp.r hs
  | child _ _ _ ih =>
    exact ih hp.r (Cont.fold (d := fun _ _ z => node .s z emp) hs (fun _ _ => .cst _) hp.l.l)

def tag : Nat → D → D
  | 0, p => pair (atom (.lit false)) p
  | i+1, p => pair (atom (.lit true)) (tag i p)

theorem tagCont (i : Nat) {p : D → D} (hp : Cont p) :
    Cont (fun v => tag i (p v)) := by
  induction i with
  | zero => exact .mk _ (.cst _) hp
  | succ _ ih => exact .mk _ (.cst _) ih

/-- Store the count, a guard witness, and a nested sum of the actual fields.
The dispatch proof never branches on the count or requires a size lemma. -/
def make (fs : Fields d b k) (i : Nat) (p : D) :=
  pair (count fs p (node .s (atom .z) emp)) (pair (atom .refl) (tag i p))

theorem makeCont (fs : Fields d b k) (i : Nat) : Cont (make fs i) :=
  .mk _ (countCont fs .id (.cst _)) (.mk _ (.cst _) (tagCont _ .id))

def invoke (r : D) {k} : Fields d b k → D → D → D
  | .result _, f, _ => f
  | .field _ _ fs, f, p => invoke r fs (app f (L p)) (R p)
  | .child _ _ fs, f, p => invoke r fs (app (app f (L p)) (app r (L p))) (R p)

theorem invokeCont (fs : Fields d b k) {r f p : D → D}
    (hr : Cont r) (hf : Cont f) (hp : Cont p) :
    Cont (fun v => invoke (r v) fs (f v) (p v)) := by
  induction fs generalizing f p with
  | result => exact hf
  | field _ _ _ ih => exact ih (hf.ap hp.l) hp.r
  | child _ _ _ ih => exact ih ((hf.ap hp.l).ap (hr.ap hp.l)) hp.r

def choose (r : D) : List (Constructor d b k) → D → D → D
  | [], _, _ => emp
  | c :: cs, ms, w =>
    condD (.lit false) (.lit true) (L w) (invoke r c.fields (L ms) (R w))
      (choose r cs (R ms) (R w))

theorem chooseCont (cs : List (Constructor d b k)) {r ms w : D → D}
    (hr : Cont r) (hm : Cont ms) (hw : Cont w) :
    Cont (fun v => choose (r v) cs (ms v) (w v)) := by
  induction cs generalizing ms w with
  | nil => exact .cst _
  | cons c cs ih => exact .cond _ _ hw.l (invokeCont _ hr hm.l hw.r) (ih hm.r hw.r)

/-- A single graph fixed point for all the methods. An indexed head takes
an extra argument, which its action on data can ignore. -/
def recG (F : Family d) (ms : D) :=
  fixD (fun r => lam (fun w => choose r F.ctors ms (R (R w))))

theorem recCont (F : Family d) : Cont (recG F) := by
  have h : Cont (fun ms =>
      Domain.diag (fun r => lam (fun w => choose r F.ctors ms (R (R w))))) :=
    .abs fun _ => .abs fun _ => chooseCont _ (.cst _) .id (.cst _)
  exact h.ap h

theorem unroll (F : Family d) (ms w : D) :
    app (recG F ms) w = choose (recG F ms) F.ctors ms (R (R w)) := by
  let step := fun r => lam (fun v => choose r F.ctors ms (R (R v)))
  have h : recG F ms = step (recG F ms) :=
    beta (f := fun u => step (app u u))
      (.abs fun _ => chooseCont _ (Cont.id.ap .id) (.cst _) (.cst _)) (Domain.diag step)
  exact (congrArg (fun u => app u w) h).trans
    (beta (f := fun v => choose (recG F ms) F.ctors ms (R (R v)))
      (chooseCont _ (.cst _) (.cst _) Cont.id.r.r) w)

theorem atTag {cs : List (Constructor d b k)} {c : Constructor d b k}
    {ok : Constructor d b k → Bool} (h : cs.find? ok = some c)
    (r p : D) (xs : List D) (hx : xs.length = cs.length) :
    ∃ f, xs[cs.findIdx ok]? = some f ∧
      choose r cs (pack xs) (tag (cs.findIdx ok) p) = invoke r c.fields f p := by
  induction cs generalizing xs with
  | nil => contradiction
  | cons a cs ih =>
    cases xs with
    | nil => contradiction
    | cons f xs =>
      rw [List.find?_cons] at h
      rw [List.findIdx_cons]
      split at h
      next e =>
        cases h
        rw [ite_eq_left e]
        refine ⟨f,rfl,?_⟩
        funext j
        simp [choose,tag,pack,pair,L,condD,atom,node]
        rfl
      next e =>
        obtain ⟨g,hg,eq⟩ := ih h xs (Nat.succ.inj hx)
        rw [ite_eq_right (by simp [e])]
        refine ⟨g,hg,?_⟩
        rw [← eq]
        funext j
        simp [choose,tag,pack,pair,L,condD,atom,node]
        rfl

def selectIndex : Bool → D → D
  | false, g => g
  | true, g => lam fun _ => g

theorem selectCont (b : Bool) {f : D → D} (h : Cont f) :
    Cont (fun x => selectIndex b (f x)) := by
  cases b
  · exact h
  · exact .abs fun _ => h

def pos (F : Family d) (c : F.Ctor) :=
  F.ctors.findIdx (fun a => a.key.level.val == c.key.level.val)

def ctor (F : Family d) (c : F.Ctor) :=
  discard F.arity (bundle (Dispatch.fieldGrades c.fields).length (make c.fields (pos F c)))

def elim (F : Family d) :=
  discard (F.arity+1) (bundle F.ctors.length (fun ms => selectIndex F.index.isSome (recG F ms)))

open Dispatch (Args applyArgs fieldGrades arg)

def vals (e : Val n) (xs : Args n) := xs.map (fun a => den a.2 e)

theorem feedArgs (e : Val n) (xs : Args n) (f : Term n) :
    den (applyArgs f xs) e = feed (den f e) (vals e xs) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih => exact ih (.app a.1 f a.2)

theorem fill {e : Val (d+n)} {u : Term (d+n)} {g : D} (i : Index d b k)
    (s : Subst (d+k) (d+n)) (h : den u e = selectIndex b g) :
    den (i.applyTo u s) e = g := by
  cases i with
  | none => exact h
  | atTerm i =>
    rw [Index.applyTo,den,h]
    exact beta (.cst _) _

theorem supplied (F : Family d) {e : Val (d+n)} {u : Term (d+n)} {g : D}
    (h : den u e = selectIndex b g) (fs : Fields d b k)
    (f : Term (d+n)) (s : Subst (d+k) (d+n)) (xs : Args (d+n))
    (hx : xs.length = (fieldGrades fs).length) :
    den (Dispatch.supply F u f s fs xs) e = invoke g fs (den f e) (pack (vals e xs)) := by
  induction fs generalizing f xs with
  | result => cases xs <;> rfl
  | field _ _ _ ih =>
    cases xs with
    | nil => contradiction
    | cons a xs => rw [Dispatch.supply, ih _ _ xs (Nat.succ.inj hx)]; rfl
  | child _ i _ ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      rw [Dispatch.supply, ih _ _ xs (Nat.succ.inj hx)]
      simp only [den,fill i s h]
      rfl

theorem feedAppend (g : D) (xs ys : List D) :
    feed g (xs ++ ys) = feed (feed g xs) ys := List.foldl_append

theorem skip (xs : List D) (j : Nat) (h : j ≤ xs.length) (f : D) :
    feed (discard j f) xs = feed f (xs.drop j) := by
  calc
    _ = feed (discard j f) (xs.take j ++ xs.drop j) := by rw [List.take_append_drop]
    _ = _ := by
      rw [feedAppend]
      have eq := discarded (xs.take j) f
      rw [List.length_take_of_le h] at eq
      rw [eq]

theorem feedCtor {F : Family d} {c : F.Ctor} {e : Val (d+n)}
    {ys : Args (d+n)} (h : ys.map Prod.fst = Dispatch.ctorGrades F c) :
    feed (ctor F c) (vals e ys) = make c.fields (pos F c) (pack (vals e (ys.drop F.arity))) := by
  have hlen := congrArg List.length h
  simp only [Dispatch.ctorGrades,List.length_append,List.length_replicate,List.length_map] at hlen
  rw [ctor,skip _ _ (by simp [vals,hlen])]
  unfold vals
  rw [← List.map_drop]
  have eq := bundled (vals e (ys.drop F.arity)) (makeCont c.fields (pos F c))
  simp only [vals,List.length_map,List.length_drop,hlen,Nat.add_sub_cancel_left] at eq
  exact eq

def methods (F : Family d) (e : Val n) (xs : Args n) :=
  ((vals e xs).drop (F.arity+1)).take F.ctors.length

theorem trim (xs : List D) (j m : Nat) :
    (xs.take (j+m)).drop j = (xs.drop j).take m := by
  induction j generalizing xs with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_add]
    cases xs with
    | nil => simp
    | cons a xs => exact ih xs

theorem feedPrefix {F : Family d} {e : Val n} {xs : Args n}
    (h : F.arity+1+F.ctors.length ≤ xs.length) :
    feed (elim F) (vals e (xs.take (F.arity+1+F.ctors.length))) =
    selectIndex F.index.isSome (recG F (pack (methods F e xs))) := by
  unfold vals
  rw [List.map_take,elim,skip _ _ (by simp only [List.length_take,List.length_map]; omega)]
  rw [trim]
  have eq := bundled (methods F e xs) (selectCont F.index.isSome (recCont F))
  have hl : (methods F e xs).length = F.ctors.length := by
    simp only [methods,vals,List.length_take,List.length_drop,List.length_map]
    omega
  rw [hl] at eq
  exact eq

def suffix (b : Bool) := if b then [Grade.zero] else []

theorem elimLength {F : Family d} {xs : Args n}
    (h : xs.map Prod.fst = Dispatch.elimGrades F) :
    xs.length = F.arity+1+F.ctors.length + (suffix F.index.isSome).length := by
  simpa only [Dispatch.elimGrades,List.length_map,List.length_append,List.length_replicate,suffix]
    using congrArg List.length h

theorem feedElim {F : Family d} {e : Val n} {xs : Args n}
    (h : xs.map Prod.fst = Dispatch.elimGrades F) :
    feed (elim F) (vals e xs) = recG F (pack (methods F e xs)) := by
  let j := F.arity+1+F.ctors.length
  have hl : j ≤ xs.length := by rw [elimLength h]; exact Nat.le_add_right _ _
  have hx : (vals e (xs.drop j)).length = (suffix F.index.isSome).length := by
    simp only [vals,List.length_map,List.length_drop,elimLength h,j,Nat.add_sub_cancel_left]
  calc
    _ = feed (elim F) (vals e (xs.take j) ++ vals e (xs.drop j)) := by
        unfold vals
        rw [← List.map_append,List.take_append_drop]
    _ = _ := by
      rw [feedAppend,feedPrefix hl]
      generalize recG F (pack (methods F e xs)) = g
      generalize vals e (xs.drop j) = ys at *
      cases hi : F.index.isSome <;> rw [hi] at hx
      · have : ys = [] := List.length_eq_zero_iff.mp hx
        rw [this]; rfl
      · cases ys with
        | nil => contradiction
        | cons y ys =>
          have : ys = [] := List.length_eq_zero_iff.mp (Nat.succ.inj hx)
          rw [this]
          exact beta (.cst _) _

theorem getMethod {F : Family d} {e : Val n} {xs : Args n}
    {j : Nat} {f : D} (h : (methods F e xs)[j]? = some f) :
    den (arg xs (F.arity+1+j)) e = f := by
  rw [methods,List.getElem?_take] at h
  split at h <;> try contradiction
  rw [List.getElem?_drop,vals,List.getElem?_map] at h
  unfold arg
  cases harg : xs[F.arity+1+j]? <;> rw [harg] at h
  · contradiction
  · exact Option.some.inj h

/-- No relation between the two parameter spines or the indices is needed. -/
theorem matched {ds : Library d} {r : Rule d} {c : r.owner.Ctor}
    {xs ys : Args (d+n)} {e : Val (d+n)}
    (h : Dispatch.Match ds r c xs ys)
    (hr : e (Slot.decl r.key.level) = elim r.owner)
    (hc : e (Slot.decl c.key.level) = ctor r.owner c) :
    den (Dispatch.call r c xs ys) e = den (Dispatch.contract r c xs ys) e := by
  let F := r.owner
  let ms := methods F e xs
  let g := recG F (pack ms)
  let p := pack (vals e (ys.drop F.arity))
  have hl : F.arity+1+F.ctors.length ≤ xs.length := by
    rw [elimLength h.methods]; exact Nat.le_add_right _ _
  have hm : ms.length = F.ctors.length := by
    simp only [ms,methods,vals,List.length_take,List.length_drop,List.length_map]
    omega
  have hy : (ys.drop F.arity).length = (fieldGrades c.fields).length := by
    have len := congrArg List.length h.fields
    simp only [Dispatch.ctorGrades,List.length_append,List.length_replicate,List.length_map] at len
    rw [List.length_drop,len,Nat.add_sub_cancel_left]
  obtain ⟨f,hf,heq⟩ := atTag h.ctor g p ms hm
  have hu : den (applyArgs r.key.term (xs.take (F.arity+1+F.ctors.length))) e =
      selectIndex F.index.isSome g := by
    rw [feedArgs,Key.term,den,hr]
    exact feedPrefix hl
  rw [Dispatch.call,den,feedArgs,feedArgs,Dispatch.head,Dispatch.head,den,den,hr,hc,
    feedElim h.methods,feedCtor h.fields,unroll]
  unfold Dispatch.contract
  dsimp only
  rw [supplied r.scheme hu _ _ _ _ hy,getMethod hf]
  exact heq

def block (types : Family d → D) (F : Family d) : List (Nat × D) :=
  ((F.key.level.val, types F) :: F.ctors.map (fun c => (c.key.level.val, ctor F c))) ++
    F.rules.map (fun r => (r.key.level.val, elim r.owner))

def entries (ds : Library d) (types : Family d → D) := ds.flatMap (block types)

def globals (ds : Library d) (types : Family d → D) (i : Fin d) : D :=
  (((entries ds types).find? (fun a => a.1 == i.val)).map Prod.snd).getD emp

theorem lookup {xs : List (Nat × D)} {i : Nat} {v : D}
    (h : (xs.map Prod.fst).Nodup) (m : (i,v) ∈ xs) :
    xs.find? (fun a => a.1 == i) = some (i,v) := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [List.find?_cons]
    rcases List.mem_cons.mp m with rfl|u
    · rw [show ((i,v).1 == i) = true from Nat.beq_refl _]
    · have ne : a.1 ≠ i := fun e =>
        h.1 (e.symm ▸ List.mem_map_of_mem (f := Prod.fst) u)
      rw [show (a.1 == i) = false from Bool.eq_false_iff.mpr (fun q => ne (Nat.eq_of_beq_eq_true q))]
      exact ih h.2 u

variable {ds : Library d} {types : Family d → D}

theorem getGlobal (ok : ds.load = true) {i : Fin d} {v : D}
    (m : (i.val,v) ∈ entries ds types) : globals ds types i = v := by
  have eq : (entries ds types).map Prod.fst = ds.flatMap Dispatch.keys := by
    rw [entries,List.map_flatMap]
    congr 1
    funext F
    rw [Dispatch.layout]
    simp [block,List.map_map,Function.comp_def]
  have h := Dispatch.nodup ok
  rw [← eq] at h
  rw [globals,lookup h m]
  rfl

theorem getType (ok : ds.load = true) {F : Family d} (h : F ∈ ds) :
    globals ds types F.key.level = types F := by
  apply getGlobal ok
  exact List.mem_flatMap.mpr ⟨_,h,List.mem_append_left _ (.head _)⟩

theorem getCtor (ok : ds.load = true) {F : Family d} (h : F ∈ ds)
    {c : F.Ctor} (m : c ∈ F.ctors) : globals ds types c.key.level = ctor F c := by
  apply getGlobal ok
  exact List.mem_flatMap.mpr ⟨_,h,List.mem_append_left _
    (.tail _ (List.mem_map.mpr ⟨c,m,rfl⟩))⟩

theorem getElim (ok : ds.load = true) {F : Family d} (h : F ∈ ds)
    {r : Rule d} (m : r ∈ F.rules) : globals ds types r.key.level = elim r.owner := by
  apply getGlobal ok
  exact List.mem_flatMap.mpr ⟨_,h,List.mem_append_right _ (List.mem_map.mpr ⟨r,m,rfl⟩)⟩

def Pinned (ds : Library d) (types : Family d → D) (e : Val (d+n)) :=
  ∀ i : Fin d, e (Slot.decl i) = globals ds types i

theorem root (ok : ds.load = true) {e : Val (d+n)} (pin : Pinned ds types e)
    {t u : Term (d+n)} (h : Dispatch.step ds t = some u) : den t e = den u e := by
  obtain ⟨r,c,xs,ys,hit,rfl,rfl⟩ := Dispatch.parts h
  obtain ⟨F,hF,hr⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hit.elim)
  exact matched hit ((pin _).trans (getElim ok hF hr))
    ((pin _).trans (getCtor ok (Dispatch.selected hit.elim).1 (List.mem_of_find?_eq_some hit.ctor)))

theorem Pinned.push {e : Val (d+n)} (pin : Pinned ds types e) (x : D) :
    Pinned (n := n+1) ds types (Domain.push e x) := by
  intro i
  rw [Slot.decl_succ]
  exact pin i

theorem discharge (e : Val n) (t : Term (n+1)) (x : Term n) :
    den (t.instantiate x) e = den t (push e (den x e)) := by
  rw [Term.instantiate,subst]
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

theorem step (ok : ds.load = true) {e : Val (d+n)} (pin : Pinned ds types e)
    {t u : Term (d+n)} (h : Step ds t u) : den t e = den u e := by
  induction h with
  | root h => exact root ok pin h
  | beta =>
    rw [den,den,discharge]
    exact beta (cont _ ((Domain.Vary.cst e).more .id)) _
  | piL _ ih | appL _ ih | appR _ ih => rw [den,den,ih pin]
  | lamL => rfl
  | piR _ ih | lamR _ ih =>
    rw [den,den]
    try apply congrArg (node .pi _)
    apply congrArg lam
    funext x
    exact ih (pin.push x)

theorem conversion (ok : ds.load = true) {e : Val (d+n)} (pin : Pinned ds types e)
    {t u : Term (d+n)} (h : Conv ds t u) : den t e = den u e := by
  induction h with
  | refl => rfl
  | red h => exact step ok pin h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem allLocals (ok : ds.load = true) {t u : Term (d+n)} (h : Conv ds t u)
    (codes : Family d → D) (locals : Val n) :
    den t (Slot.split locals (globals ds codes)) = den u (Slot.split locals (globals ds codes)) :=
  conversion ok (types := codes) (fun i => Slot.split_decl _ _ i) h

open Domain (H piG readG enter dom fam)

/-- A valuation assigns each variable a member of its denoted type.
Here the images are graph values. Computability.Real works with syntax. -/
def Real (Γ : Context n) (e : Val n) := ∀ i, H (e i) (den (Γ i) e)

theorem Real.push {Γ : Context n} {e : Val n} {a : Term n} {x : D}
    (r : Real Γ e) (h : H x (den a e)) : Real (Context.push Γ a) (Domain.push e x) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Context.push,Slot.cons_zero,Term.weaken,rename]
    exact h
  | succ i =>
    rw [Context.push,Slot.cons_succ,Term.weaken,rename]
    exact r i

def Valid (ds : Library d) (types : Family d → D) (Γ : Context (d+n))
    (t a : Term (d+n)) :=
  ∀ {e : Val (d+n)}, Pinned ds types e → Real Γ e → H (den t e) (den a e)

variable {Γ : Context (d+n)} {e : Val (d+n)} {a : Term (d+n)}
  {u : Term (d+(n+1))} {j : Nat}

theorem lamBeta (t : Term (n+1)) (v : Val n) (x : D) :
    app (lam fun y => den t (push v y)) x = den t (push v x) :=
  beta (cont _ ((Domain.Vary.cst v).more .id)) _

theorem atU (h : Valid ds types Γ a (.univ j)) (p : Pinned ds types e) (r : Real Γ e) :
    H (den a e) (atom (.u j)) := h p r

theorem into (h : Valid (n := n+1) ds types (Context.push Γ a) u (.univ j))
    (p : Pinned ds types e) (r : Real Γ e) :
    ∀ x, H x (den a e) → H (app (lam fun y => den u (push e y)) x) (atom (.u j)) := by
  intro x hx
  rw [lamBeta]
  exact h (p.push x) (r.push hx)

/-- Real includes the declaration slots. Loading alone does not supply Real. -/
theorem fundamental (ok : ds.load = true) {t : Term (d+n)}
    (h : HasType d (Conv ds) Γ t a) : Valid ds types Γ t a := by
  induction h with
  | var => exact fun _ r => r _
  | univ => exact fun _ _ => enter (.uni rfl (by exact Nat.lt_succ_self _))
  | conv _ _ c ih _ =>
    intro e p r
    rw [← conversion ok p c]
    exact ih p r
  | pi _ _ ih jh =>
    intro e p r
    exact enter (piG (atU ih p r) (into jh p r))
  | lam _ _ _ ih jh kh =>
    intro e p r
    rw [den,den]
    refine (readG (piG (atU ih p r) (into jh p r))).mpr ?_
    intro x hx
    simp only [dom,fam,lamBeta]
    exact kh (p.push x) (r.push hx)
  | app _ _ _ _ ih jh kh lh =>
    intro e p r
    rw [den,discharge]
    have he := ((readG (piG (atU ih p r) (into jh p r))).mp (kh p r)) _ (lh p r)
    simp only [dom,fam,lamBeta] at he
    exact he

end Operations

end Linea.Core.Semantics
