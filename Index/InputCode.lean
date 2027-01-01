module
public import Index.Candidates
@[expose] public section
namespace Index
variable {Q A : Type} {J : Band}

abbrev Rule (n : ℕ) := Fin n × Bool × Fin n × Fin n

-- A finite data file. Colors are offsets in the interval, and each
-- transition contains the current state, letter and two child states.
structure InputCode where
  band : Band
  size : ℕ
  start : Fin size
  priority : List (Color band)
  rows : List (Rule size)

def inputColor (d : InputCode) (x : Fin d.size) :=
  d.priority[x.val]?.getD (base d.band)

def inputRules (d : InputCode) : NPTA d.band Bool (Fin d.size) :=
  fun x a c f => c = inputColor d x ∧ (x,a,f false,f true) ∈ d.rows

def inputLanguage (d : InputCode) : Tree Bool → Prop := NRun (inputRules d) d.start

theorem input_run (d : InputCode) (t : Tree Bool) :
    inputLanguage d t ↔ ∃ s : Tree (Fin d.size), s [] = d.start ∧
      (∀ u, (s u,t u,s (false::u),s (true::u)) ∈ d.rows) ∧
      ∀ p, Down p → Good true (fun i => color d.band (inputColor d (s (p i)))) := by
  constructor
  · rintro ⟨s,c,e,h,r⟩
    refine ⟨s,e,fun u => (h u).2,?_⟩
    rwa [show c = (fun u => inputColor d (s u)) from funext (fun u => (h u).1)] at r
  · rintro ⟨s,e,h,r⟩
    exact ⟨s,_,e,fun u => ⟨rfl,h u⟩,r⟩

def inputTable (d : InputCode) : BoolTable (nondetTest (inputRules d)) where
  read q a w := decide (∃ (c : Color d.band) (f : Bool → Fin d.size),
    (c = inputColor d q ∧ (q,a,f false,f true) ∈ d.rows) ∧ ∀ b, w (b,f b,c) = true)
  spec _ _ _ := decide_eq_true_iff

def inputPresentation (d : InputCode) : Presentation (inputLanguage d) :=
  rephrase (present (listFin d.size) (inputTable d) d.start) (nondet_run _ _)

def inputSearch (J : Band) (d : InputCode) := indexSearch listBool J (inputPresentation d)

theorem input_search (J : Band) (d : InputCode) :
    (∃ n, inputSearch J d n = true) ↔ Recognizes J (inputLanguage d) :=
  index_search _ _ _

def stateNumber (s : Listing Q) (q : Q) : Fin s.states.length :=
  letI := s.eq
  ⟨s.states.idxOf q,List.idxOf_lt_length_of_mem (s.all q)⟩

theorem state_number (s : Listing Q) (q : Q) : s.states.get (stateNumber s q) = q := by
  let _ := s.eq
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (s.all q))

def outputCode (s : Listing Q) (q : Q) (k : Q → Color J)
    (read : Q → Bool → (Bool → Q) → Bool) : InputCode :=
  let u := listFin s.states.length
  let r := listPair u (listPair listBool (listPair u u))
  ⟨J,_,stateNumber s q,s.states.map k,
    r.states.filter fun z => read (s.states.get z.1) z.2.1
      (fun b => s.states.get (if b then z.2.2.2 else z.2.2.1))⟩

theorem output_rule (s : Listing Q) (q : Q) (k : Q → Color J)
    (read : Q → Bool → (Bool → Q) → Bool) (x : Fin s.states.length) (a : Bool)
    (c : Color J) (f : Bool → Fin s.states.length) :
    inputRules (outputCode s q k read) x a c f ↔
      c = k (s.states.get x) ∧ read (s.states.get x) a (s.states.get ∘ f) = true := by
  let u := listFin s.states.length
  let r := listPair u (listPair listBool (listPair u u))
  have m := r.all (x,a,f false,f true)
  have h : (fun b : Bool => s.states.get (if b then f true else f false)) = s.states.get ∘ f := by
    funext i; cases i <;> rfl
  have e : inputColor (outputCode s q k read) x = k (s.states.get x) := by
    change (s.states.map k)[x.val]?.getD (base J) = k _
    rw [List.getElem?_map,List.getElem?_eq_getElem x.isLt]
    rfl
  change (c = _ ∧ (x,a,f false,f true) ∈ r.states.filter _) ↔ _
  rw [e,List.mem_filter,and_iff_right m]
  simp only [h]

theorem output_run (s : Listing Q) (q : Q) (k : Q → Color J)
    (read : Q → Bool → (Bool → Q) → Bool) (t : Tree Bool) :
    inputLanguage (outputCode s q k read) t ↔
    NRun (fun x a c f => c = k x ∧ read x a f = true) q t := by
  constructor
  · rintro ⟨v,c,e,r,h⟩
    exact ⟨s.states.get ∘ v,c,(congrArg s.states.get e).trans (state_number s q),
      fun u => (output_rule s q k read _ _ _ _).mp (r u),h⟩
  · rintro ⟨v,c,e,r,h⟩
    refine ⟨stateNumber s ∘ v,c,congrArg (stateNumber s) e,fun u =>
      (output_rule s q k read _ _ _ _).mpr ?_,h⟩
    have eq : s.states.get ∘ (fun b => (stateNumber s ∘ v) (b::u)) = fun b => v (b::u) := by
      funext i; simp only [Function.comp_apply,state_number]
    erw [eq,Function.comp_apply,state_number]
    exact r u

variable {B : Test J Bool Q}

def compileInput (s : Listing Q) (b : BoolTable B) (q : Q) :=
  let M := watchMonitor J s
  outputCode (bundleList M s) (@bundleStart Q J s.eq M q) (fun z => M.rank z.2)
    (fun z a f => bundleRead M s b z a (M.rank z.2) f)

theorem compile_input (s : Listing Q) (b : BoolTable B) (q : Q) (t : Tree Bool) :
    inputLanguage (compileInput s b q) t ↔ Accept B q t := by
  let _ := s.eq
  let M := watchMonitor J s
  have e : (fun (z : BundleState M) a c f =>
      c = M.rank z.2 ∧ bundleRead M s b z a (M.rank z.2) f = true) = bundleRules M B := by
    funext z a c f
    simp only [bundle_read,bundleRules,true_and]
  unfold compileInput
  rw [output_run]
  exact (congrArg (fun R => NRun R (bundleStart M q) t) e).to_iff.trans (remove_alternation M B q t)

end Index
