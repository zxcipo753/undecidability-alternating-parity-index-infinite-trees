module
public import Index.SearchPrograms
@[expose] public section
namespace Index
namespace Effective

def ndRow (d : InputCode) (x : Rule d.size) : Column :=
  let c := (inputColor d x.1).val
  (x.1.val,letterId listBool x.2.1,[(false,x.2.2.1.val,c),(true,x.2.2.2.val,c)])

def ndData (d : InputCode) : Raw :=
  (d.size,d.band.lo,d.band.width,d.start.val,d.rows.map (ndRow d))

theorem nd_realizes (d : InputCode) :
    Realizes listBool equalId (d.rows.map (ndRow d)) (nondetTest (inputRules d)) := by
  intro q a P
  constructor
  · rintro ⟨_,f,⟨rfl,m⟩,w⟩
    refine ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,⟨rfl,by simp [equalId,ndRow]⟩,?_⟩
    intro z h
    simp only [ndRow,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact w false
    · exact w true
  · rintro ⟨c,m,⟨e,t⟩,w⟩
    obtain ⟨⟨p,b,x,y⟩,v,rfl⟩ := List.mem_map.mp m
    obtain rfl : p = q := Fin.ext e
    obtain rfl : b = a := (letter_inj listBool) (of_decide_eq_true t)
    refine ⟨inputColor d p,fun i => if i then y else x,⟨rfl,v⟩,?_⟩
    rintro (_|_)
    · exact w _ List.mem_cons_self
    · exact w _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem nd_reflects (d : InputCode) :
    Reflects listBool false equalId (ndData d) (inputPresentation d) := by
  constructor
  · change (d.size,d.band.lo,d.band.width) =
      (count (listFin d.size),d.band.lo,d.band.width)
    rw [count_eq,Fintype.card_fin]
  · intro g
    exact (evaluate_exact listBool false (nd_realizes d) d.start g).trans
      (nondet_run _ _ _)

def readFields (k : ℕ) : NumericInput :=
  (Encodable.decode k : Option NumericInput).getD (0,0,0,0,[],[])

def valid (t : NumericInput) := decide (2 ≤ t.2.1) && decide (0 < t.2.2.1)

def rawFields (t : NumericInput) : Raw :=
  let w := t.2.1
  let n := t.2.2.1
  let p := t.2.2.2.2.1
  (n,t.1,w,t.2.2.2.1 % n,t.2.2.2.2.2.map fun x =>
    let c := (p[x.1 % n]?.getD 0) % w
    (x.1 % n,letterId listBool x.2.1,[(false,x.2.2.1 % n,c),(true,x.2.2.2 % n,c)]))

theorem readFields_rec : Primrec readFields :=
  Primrec.option_getD.comp Primrec.decode (.const _)

theorem valid_rec : Primrec valid := by
  change Primrec (fun t => valid t)
  unfold valid
  program

theorem rawFields_rec : Primrec rawFields := by
  change Primrec (fun t => rawFields t)
  unfold rawFields
  dsimp only
  program
  exact (Primrec.dom_bool (letterId listBool)).comp (by program)

theorem read_valid (k : ℕ) : valid (readFields k) = (readInput k).isSome := by
  unfold readFields readInput
  cases Encodable.decode (α := NumericInput) k with
  | none => rfl
  | some t =>
    rcases t with ⟨j,w,n,q,p,l⟩
    simp only [valid,Option.getD_some,Option.bind_some,loadInput]
    split <;> simp_all

theorem read_fields {k : ℕ} {d : InputCode} (h : readInput k = some d) :
    rawFields (readFields k) = ndData d := by
  unfold readInput at h
  unfold readFields
  cases e : Encodable.decode (α := NumericInput) k with
  | none => simp [e] at h
  | some t =>
    rcases t with ⟨j,w,n,q,p,l⟩
    rw [e,Option.bind_some] at h
    simp only [loadInput] at h
    split at h
    next ok =>
      obtain rfl := Option.some.inj h
      simp only [rawFields,ndData,Option.getD_some,ndRow,loadRow,inputColor,
        List.map_map,Function.comp_def,List.getElem?_map,boundedIndex]
      congr 4
      apply List.map_congr_left
      intro x _
      cases p[x.1 % n]? <;> rfl
    next => contradiction

structure Decoded where
  k : ℕ
  i : ℕ
  d : InputCode
  ok : readInput k = some d

def codes (u : Decoded) : Duo := (u.k,u.i)

theorem input_search_known (J : Band) :
    Known codes (fun u => inputSearch J u.d u.i) := by
  have k : Known codes (fun u => ndData u.d) :=
    ⟨fun z => rawFields (readFields z.1),rawFields_rec.comp (readFields_rec.comp .fst),
      fun u => read_fields u.ok⟩
  have h : Observed listBool false codes (fun u => inputPresentation u.d) := by
    apply from_data equal_rec k
    intro u
    exact nd_reflects _
  have hi : Known codes Decoded.i := ⟨Prod.snd,.snd,fun _ => rfl⟩
  exact index_rec h J hi

theorem guard_search (J : Band) (b : Duo → Bool)
    (e : ∀ u : Decoded, b (codes u) = inputSearch J u.d u.i) (k i : ℕ) :
    (valid (readFields k) && b (k,i)) = numericSearch J k i := by
  rw [read_valid]
  unfold numericSearch
  generalize v : readInput k = o
  cases o with
  | none => rfl
  | some d =>
    change b (k,i) = inputSearch J d i
    exact e ⟨k,i,d,v⟩

theorem numericSearch_primrec (J : Band) : Primrec₂ (numericSearch J) := by
  obtain ⟨b,p,e⟩ := input_search_known J
  unfold Primrec₂
  have test : Primrec (fun z : Duo => valid (readFields z.1) && b z) :=
    Primrec.and.comp (valid_rec.comp (readFields_rec.comp .fst)) p
  exact test.of_eq fun z => guard_search J b e z.1 z.2

theorem numerical_index_re (J : Band) : REPred (NumericalIndex J) :=
  search_re (numericSearch_primrec J) (numeric_search J)

theorem zero_two_re : REPred (NumericalIndex ⟨0,3,by decide⟩) :=
  numerical_index_re _

end Effective
end Index
