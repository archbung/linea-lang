import Linea.Core.Mixed.MapGraphAction

/-! Even a partial graph can supply a tag without supplying a complete
tuple. Project the fields in order and rebuild that same tag. -/
namespace Linea.Core.Mixed.MapGraph
open Semantics Domain Operations
variable {d k : Nat} {b c : Bool} {e : D → Val (d+k)} {S g x : D → D}

theorem direct_cont (i : Index d b k) (he : Vary e) (hg : Cont g) (hx : Cont x) :
    Cont (fun y => direct i (e y) (g y) (x y)) := by
  cases i with
  | none => exact hg.ap hx
  | atTerm j => exact (hg.ap (cont j he)).ap hx

theorem reply_cont (p : Reply d b k) (he : Vary e) (hg : Cont g) (hx : Cont x) :
    Cont (fun y => reply p (e y) (g y) (x y)) := by
  induction p generalizing x with
  | direct i => exact direct_cont i he hg hx
  | bind q a rest ih =>
    exact .abs fun z => ih (he.more (.cst z)) (hx.ap (.cst z))

theorem reply_apply (p : Reply d b (k+1)) (e : Val (d+k)) (q : Grade)
    (a : Term (d+k)) (g x z : D) :
    app (reply (.bind q a p) e g x) z = reply p (push e z) g (app x z) :=
  beta (reply_cont p ((Vary.cst e).more .id) (.cst g) ((Cont.cst x).ap .id)) z

theorem method_cont (row : ResponseRow d c b k) (he : Vary e) (hg : Cont g) (hx : Cont x) :
    Cont (fun y => method row (e y) (g y) (x y)) := by
  induction row generalizing x with
  | result => exact hx
  | field q a rest ih =>
    exact .abs fun z => ih (he.more (.cst z)) (hx.ap (.cst z))
  | child q p rest ih =>
    exact .abs fun z => ih (he.more (.cst z)) (hx.ap (reply_cont p he hg (.cst z)))

private theorem params_cont (L : Layer d k) (m : Nat) (he : Vary e) (hS : Cont S) :
    Vary (fun y => params m L (e y) (S y)) := by
  intro i
  cases i using Slot.cases (d := d) (n := m) with
  | g j => simp only [params, Slot.split_decl]; exact he _
  | l i =>
    let fs := (L.args.take L.carrier).map (fun a y => den a (e y)) ++ [S] ++
      (L.args.drop L.carrier).map (fun a y => den a (e y))
    have hs : ∀ f ∈ fs, Cont f := by
      intro f hf
      simp only [fs, List.mem_append, List.mem_map, List.mem_singleton] at hf
      rcases hf with ((⟨a,_,rfl⟩|rfl)|⟨a,_,rfl⟩)
      · exact cont _ he
      · exact hS
      · exact cont _ he
    have h (y : D) : actuals L (e y) (S y) = fs.map (fun f => f y) := by
      simp only [actuals, fs, List.map_append, List.map_map, List.map_take, List.map_drop,
        List.map_cons, List.map_nil, Function.comp_def]
    simp only [params, Slot.split_loc, h, List.getElem?_map]
    cases hf : fs[m-1-i.val]? with
    | none => exact .cst _
    | some f => exact hs _ (List.mem_of_getElem? hf)

private theorem arms_cont (j : Nat) (F T : Family d) {env : D → Val (d+F.arity)}
    (he : Vary env) (hg : Cont g) (as' : List F.Ctor) (ts : List T.Ctor) :
    Cont (fun y => pack (arms b j F T (env y) (g y) as' ts)) := by
  induction as' generalizing ts with
  | nil => exact .cst _
  | cons a as' ih =>
    cases ts with
    | nil => exact .cst _
    | cons t ts =>
      simp only [arms, pack]
      refine Cont.mk _ ?_ (ih ts)
      cases mark b j F a with
      | none => exact .cst _
      | some row => exact method_cont row he hg (.cst _)

theorem act_cont (cat : Catalog d) (v : Nat) (res : Result d b k)
    (he : Vary e) (hS : Cont S) (hg : Cont g) (hx : Cont x) :
    Cont (fun y => act cat v res (e y) (S y) (g y) (x y)) := by
  induction res generalizing x with
  | fixed => exact hx
  | direct i => exact direct_cont i he hg hx
  | request q a rest ih => exact .abs fun z => ih (he.more (.cst z)) (hx.ap (.cst z))
  | layer L =>
    simp only [act, layer]
    cases resolve cat (L.source v) with
    | none => exact .cst _
    | some F =>
      cases resolve cat L.target with
      | none => exact .cst _
      | some T =>
        have hm := arms_cont (b := b) L.carrier F T (params_cont L _ he hS) hg F.ctors T.ctors
        exact chooseCont _ (comp (recCont F) hm) hm hx.r.r

theorem request_apply (cat : Catalog d) (v : Nat) (rest : Result d b (k+1))
    (e : Val (d+k)) (q : Grade) (a : Term (d+k)) (S g x z : D) :
    app (act cat v (.request q a rest) e S g x) z =
      act cat v rest (push e z) S g (app x z) :=
  beta (act_cont cat v rest ((Vary.cst e).more .id) (.cst S) (.cst g) ((Cont.cst x).ap .id)) z

def fields {k} (row : ResponseRow d c b k) (e : Val (d+k)) (g p : D) : List D :=
  match row with
  | .result _ => []
  | .field _ _ rest => L p :: fields rest (push e (L p)) g (R p)
  | .child _ replySlot rest =>
    reply replySlot e g (L p) :: fields rest (push e (L p)) g (R p)

private theorem dispatch_fields {xs : Fields d c k} {row : ResponseRow d c b k}
    {j : Nat} {ok : Fin (d+k) → Bool} (marked : markFields b j ok xs = some row)
    (e : Val (d+k)) (g p f r : D) :
    invoke r xs (method row e g f) p = feed f (fields row e g p) ∧
      (fields row e g p).length = piCount (xs.ctor (.univ 0)) := by
  induction xs generalizing j f p with
  | child => contradiction
  | result i =>
    rw [markFields] at marked
    split at marked <;> cases marked
    cases i <;> exact ⟨rfl,rfl⟩
  | field q a rest ih =>
    rw [markFields] at marked
    split at marked
    · obtain ⟨tail, good, rfl⟩ := Option.map_eq_some_iff.mp marked
      rw [invoke, method, fields, beta (method_cont tail ((Vary.cst e).more .id)
        (.cst g) ((Cont.cst f).ap .id)), List.length_cons, Fields.ctor, piCount]
      obtain ⟨eq,len⟩ := ih good (push e (L p)) (R p) (app f (L p))
      exact ⟨eq, congrArg Nat.succ len⟩
    · obtain ⟨slot,_,h⟩ := Option.bind_eq_some_iff.mp marked
      obtain ⟨tail,good,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      rw [invoke, method, fields, beta (method_cont tail ((Vary.cst e).more .id)
        (.cst g) ((Cont.cst f).ap (reply_cont slot (.cst e) (.cst g) .id))),
        List.length_cons, Fields.ctor, piCount]
      obtain ⟨eq,len⟩ := ih good (push e (L p)) (R p) (app f (reply slot e g (L p)))
      exact ⟨eq, congrArg Nat.succ len⟩

private theorem arity_count (xs : Fields d c k) :
    piCount (xs.ctor (.univ 0)) = (Dispatch.fieldGrades xs).length := by
  induction xs with
  | result i => cases i <;> rfl
  | field q a rest ih | child q a rest ih =>
    rw [Fields.ctor, piCount, Dispatch.fieldGrades, List.length_cons]
    exact congrArg Nat.succ ih

variable {F T : Family d} {j v u i : Nat} {a : F.Ctor} {t : T.Ctor}

theorem row_arity (ok : aligned b j F T v u = true)
    (src : F.ctors[i]? = some a) (dst : T.ctors[i]? = some t) :
    piCount (a.fields.ctor (.univ 0)) = (Dispatch.fieldGrades t.fields).length := by
  rw [← arity_count]
  unfold aligned at ok
  split at ok <;> try contradiction
  rename_i ar
  split at ok <;> try contradiction
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  have h := ok.2
  change F.ctors.map (fun c => c.fields.ctor (.univ 0)) =
    (ar ▸ T.ctors.map (fun c => c.fields.ctor (.univ 0)) : List (Term (d+F.arity))) at h
  cases F
  cases T
  simp only at ar
  subst_vars
  have eq := congrArg (fun xs => xs[i]?) h
  simp only [List.getElem?_map, src, dst, Option.map_some, Option.some.injEq] at eq
  exact congrArg piCount eq

theorem select_tag {as' : List F.Ctor} {ts : List T.Ctor}
    {row : ResponseRow d F.index.isSome b F.arity}
    (src : as'[i]? = some a) (dst : ts[i]? = some t)
    (marked : mark b j F a = some row) (e : Val (d+F.arity)) (g p r : D) :
    choose r as' (pack (arms b j F T e g as' ts)) (tag i p) =
      invoke r a.fields (method row e g
        (bundle (Dispatch.fieldGrades t.fields).length (make t.fields (pos T t)))) p := by
  induction as' generalizing i ts with
  | nil => contradiction
  | cons c cs ih =>
    cases ts with
    | nil => contradiction
    | cons h ts =>
      cases i with
      | zero =>
        cases src
        cases dst
        funext z
        simp [choose, arms, pack, marked, tag, pair, condD, L, atom, node]
        rfl
      | succ i =>
        rw [← ih (i := i) (ts := ts) src dst]
        funext z
        simp [choose, arms, pack, tag, pair, condD, L, atom, node]
        rfl

private theorem position_eq {ds : Library d} (ok : allocated ds = true)
    {id : InstanceId} (found : resolve (catalog ds) id = some T)
    (dst : T.ctors[i]? = some t) : pos T t = i := by
  have nd : (T.ctors.map (fun c => c.key.level.val)).Nodup := by
    obtain ⟨entry, h, rfl⟩ := Option.map_eq_some_iff.mp found
    have mem := List.mem_of_find?_eq_some h
    obtain ⟨blk, hb, he⟩ := List.mem_filterMap.mp mem
    cases blk with
    | codata => contradiction
    | data a =>
      cases he
      have ord := (block_order ok hb).imp fun h => Nat.ne_of_lt h
      simp only [Block.roles, List.map_cons, List.map_append, List.map_map,
        Function.comp_def, List.pairwise_cons, List.pairwise_append] at ord
      exact ord.2.1
  unfold pos
  generalize T.ctors = cs at *
  induction cs generalizing i with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.findIdx_cons]
    cases i with
    | zero =>
      cases dst
      rw [ite_eq_left (show (t.key.level.val == t.key.level.val) = true from Nat.beq_refl _)]
    | succ i =>
      have tail : cs[i]? = some t := dst
      have ne : ¬(c.key.level.val == t.key.level.val) = true := fun h =>
        nd.1 (List.mem_map.mpr ⟨_,List.mem_of_getElem? tail,(Nat.eq_of_beq_eq_true h).symm⟩)
      rw [ite_eq_right ne, ih tail nd.2]

theorem layer_empty (b : Bool) (cat : Catalog d) (v : Nat) (l : Layer d k)
    (e : Val (d+k)) (S g : D) : layer b cat v l e S g emp = emp := by
  unfold layer
  split
  · rename_i F T _ _
    cases F.ctors with
    | nil => rfl
    | cons a as' => funext z; simp [choose, condD, L, R, emp]
  · rfl

/-- The tag alone suffices. The payload can be any graph, including
one missing fields. Each output field uses the matching input projection. -/
theorem layer_tag {ds : Library d} (ok : allocated ds = true) {l : Layer d k}
    (source : resolve (catalog ds) (l.source v) = some F)
    (target : resolve (catalog ds) l.target = some T)
    (matchFT : aligned b l.carrier F T v u = true)
    (src : F.ctors[i]? = some a) (dst : T.ctors[i]? = some t)
    {row : ResponseRow d F.index.isSome b F.arity}
    (marked : mark b l.carrier F a = some row) (e : Val (d+k)) (S g : D)
    {x p : D} (tagged : R (R x) = tag i p) :
    layer b (catalog ds) v l e S g x =
      make t.fields i (pack (fields row (params F.arity l e S) g p)) := by
  rw [layer, source, target]
  dsimp only
  rw [tagged, select_tag src dst marked, position_eq ok target dst]
  obtain ⟨_,_,markRow⟩ := Option.bind_eq_some_iff.mp marked
  obtain ⟨eq,len⟩ := dispatch_fields markRow (params F.arity l e S) g p
    (bundle (Dispatch.fieldGrades t.fields).length (make t.fields i))
    (recG F (pack (arms b l.carrier F T (params F.arity l e S) g F.ctors T.ctors)))
  have made := bundled (fields row (params F.arity l e S) g p) (makeCont t.fields i)
  rw [len, row_arity matchFT src dst] at made
  exact eq.trans made

/-- Every tag in the source of a valid emitted layer has a matching
target constructor. Neither the row nor the target arity is a premise. -/
theorem emitted_tag {ds : Library d} (ok : allocated ds = true)
    {boundary : Fin d} {is : List (Intro d)} {I : Intro d} {l : Layer d k}
    (hi : I ∈ is) (valid : layerOK (catalog ds) boundary b u is l = true)
    {n : Nat} {s : Subst (d+k) (d+n)} (hs : Fixed s)
    {e : Val (d+n)} (pin : Pin (catalog ds) e)
    {S Y g x y : Term (d+n)}
    (gen : layerAction b (catalog ds) I.level l s S Y g x = some y)
    (source : resolve (catalog ds) (l.source I.level) = some F)
    (src : F.ctors[i]? = some a) {p : D} (tagged : R (R (den x e)) = tag i p) :
    ∃ (T : Family d) (t : T.Ctor) (row : ResponseRow d F.index.isSome b F.arity),
      resolve (catalog ds) l.target = some T ∧ T.ctors[i]? = some t ∧
      mark b l.carrier F a = some row ∧
      den y e = make t.fields i (pack
        (fields row (params F.arity l (fun j => den (s j) e) (den S e)) (den g e) p)) := by
  rw [layer_eq hs pin hi valid gen]
  rw [layerOK] at valid
  split at valid <;> try contradiction
  rename_i T target
  have matchFT := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 I hi
  rw [source] at matchFT
  change aligned b l.carrier F T I.level u = true at matchFT
  have bound : i < T.ctors.length := by
    rw [← aligned_length matchFT]
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp src
    exact lt
  obtain ⟨row,marked⟩ := Option.isSome_iff_exists.mp
    ((aligned_marks matchFT).1 a (List.mem_of_getElem? src))
  have dst := List.getElem?_eq_getElem bound
  exact ⟨T,_,row,target,dst,marked,layer_tag ok source target matchFT src dst marked _ _ _ tagged⟩

end Linea.Core.Mixed.MapGraph
