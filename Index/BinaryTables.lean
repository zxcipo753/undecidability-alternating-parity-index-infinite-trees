module
public import Index.WideTables
public import Index.Numbers
@[expose] public section
namespace Index
namespace Compile
variable {A Q G : Type} {J K : Band} {L : Tree A → Prop}

def loc (s : Listing A) (a : A) := List.replicate (stateNumber s a).val false

theorem loc_inj (s : Listing A) : Function.Injective (loc s) := by
  intro a b e
  have h : stateNumber s a = stateNumber s b := Fin.ext (by simpa [loc] using congrArg List.length e)
  exact (state_number s a).symm.trans ((congrArg s.states.get h).trans (state_number s b))

def pick (s : Listing A) (a : A) (t : Tree Bool) : List A → A
  | [] => a
  | b::l => if t (loc s b) then b else pick s a t l

def codeLayout (s : Listing A) : Layout A Bool :=
  ⟨fun _ => false,fun _ => false,fun a u => decide (u = loc s a)⟩

def unpackWord (s : Listing A) (a : A) (t : Tree Bool) : Tree A :=
  fun u => pick s a (subtree t (true::slot u)) s.states

theorem code_retract (s : Listing A) (a : A) (t : Tree A) :
    unpackWord s a (encode (codeLayout s) t) = t := by
  funext u
  unfold unpackWord
  rw [encode_side]
  suffices ∀ l, t u ∈ l → pick s a ((codeLayout s).side (t u)) l = t u from this _ (s.all _)
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    intro h
    rw [pick]
    by_cases e : b = t u
    · subst b; simp [codeLayout]
    · have ne : loc s b ≠ loc s (t u) := fun h => e (loc_inj s h)
      have n : (codeLayout s).side (t u) (loc s b) ≠ true := by simp [codeLayout,ne]
      rw [ite_eq_right n]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

def pathCode (J : Band) (u : Addr) (b : Bool) : FixedTable J (fun t => t u = b) := by
  suffices ∀ v : Addr, FixedTable J (fun t => t v.reverse = b) from
    fixedChange (this u.reverse) (by simp)
  intro v
  induction v with
  | nil => exact rootCheck J (· = b)
  | cons d v ih => exact fixedChange (fixedNext ih d) (by simp [subtree])

def pickCode (J : Band) (s : Listing A) (a y : A) :
    (l : List A) → FixedTable J (fun t => pick s a t l = y)
  | [] =>
    letI := s.eq
    rootCheck J (fun _ : Bool => a = y)
  | b::l => by
    letI := s.eq
    refine fixedChange (fixedOr
      (fixedAnd (pathCode J (loc s b) true) (rootCheck J (fun _ : Bool => b = y)))
      (fixedAnd (pathCode J (loc s b) false) (pickCode J s a y l))) ?_
    intro t
    cases e : t (loc s b) <;> simp [pick,e]

def binaryTable (s : Listing A) (a : A) (x : FixedTable J L) :
    FixedTable J (fun t => L (unpackWord s a t)) := by
  letI := enumerated s
  let H := fun y t => pick s a t s.states = y
  let B := selectLetter x.test
  have m : MonotoneInput B := fun _ _ _ _ _ h ⟨y,l,p⟩ => ⟨y,h _ l,p⟩
  let tab : SignalTable B := ⟨fun q _ v w => decide (∃ y, v y = true ∧ x.table.read q y w = true),
    by intro q z v w; simp only [B,selectLetter,decide_eq_true_eq,x.table.spec]⟩
  refine fixedChange (fixedExpand (K := H) s x.states m tab x.start
    (fun y => pickCode J s a y s.states)) ?_
  intro t
  refine Iff.trans ?_ (x.spec (unpackWord s a t))
  apply embed (run_bound x.test (unpackWord s a t)) id Function.injective_id _ ([],x.start)
  intro z P
  constructor
  · exact fun p => ⟨_,rfl,p⟩
  · rintro ⟨y,l,p⟩
    change unpackWord s a t z.1 = y at l
    subst y; exact p

theorem binary_exact (s : Listing A) (a : A) (L : Tree A → Prop) (J : Band) :
    Recognizes J (fun t => L (unpackWord s a t)) ↔ Recognizes J L := by
  constructor
  · rintro ⟨S,f,B,q,e⟩
    refine ⟨_,f,collapse B (codeLayout s),q,fun t => ?_⟩
    rw [collapse_exact,e]; simp only [code_retract]
  · intro h
    obtain ⟨x⟩ := fixed_available h
    exact fixed_language (binaryTable s a x)

def tagTable {P N : Tree Bool → Prop} (x : FixedTable J P) (y : FixedTable J N) :
    FixedTable J (tag P N) :=
  fixedChange (fixedOr (fixedAnd (rootCheck J (· = true)) (fixedNext y false))
    (fixedAnd (rootCheck J (· = false)) (fixedNext x false))) (by
      intro t; cases e : t [] <;> simp [tag,e])

variable [Listable Q] [Listable G]

noncomputable def target (J : Band) (M : MachineRule Q G) :=
  let v := signedCode J M
  let al := listing (Letter J)
  total (J := J) (listedDecode al (evidenceList al v) (prescribed J M) (evidenceSystem v))

def output (J : Band) (M : MachineRule Q G) :=
  let d := unpackWord (listing (Letter J)) (pad J)
  tag (fun t => target J M (d t)) (fun t => W (J := J) (d t))

def alternating (width : 3 ≤ J.width) (s : Span J K) (M : MachineRule Q G) :
    FixedTable K (output J M) := by
  let v := signedCode J M
  let al := listing (Letter J)
  let d := totalCode width s al (evidenceList al v) (coverCode width M) (evidenceTests width v)
    (forced_disjoint J M)
  exact tagTable (binaryTable al (pad J) d) (binaryTable al (pad J) (embedTable s (fixedGame J)))

theorem target_iff (width : 3 ≤ J.width) (M : MachineRule Q G) :
    Recognizes J (target J M) ↔ Halts M := by
  let v := signedCode J M
  let al := listing (Letter J)
  let dl := evidenceList al v
  let r := listedDecode (J := J) al dl (prescribed J M) (evidenceSystem v)
  have h := effective_comparisons width al (coverCode width M) v (forced_sub J M)
    (forced_disjoint J M)
  rw [← prescribed_iff width M]
  constructor
  · rintro ⟨S,f,B,q,e⟩
    by_contra no
    obtain ⟨s,dec,le⟩ := h.2.2.2.2 no Unit (fun _ => S) (fun _ => B)
    apply (positive J).2
    refine ⟨S,f,collapse B (attach s),q,collapse_order (fun m l i => le m l i ()),?_⟩
    intro g z
    rw [collapse_exact,e]
    exact normal_total (read := r) dec g z
  · intro p
    obtain ⟨L,t,k⟩ := h.2.2.2.1 p
    exact implement_total width id (fun _ => rfl)
      (fixed_language (bottomCode al dl (coverCode width M) (evidenceTests width v)))
      (fixed_language (topCode al dl (coverCode width M) (evidenceTests width v))) t k

theorem output_exact (width : 3 ≤ J.width) (M : MachineRule Q G) :
    (Recognizes J (output J M) ↔ Halts M) ∧ ¬ Recognizes (up J) (output J M) := by
  unfold output
  dsimp only
  rw [tag_exact,tag_exact,binary_exact,binary_exact,binary_exact,binary_exact]
  exact ⟨(and_iff_left (game_test J)).trans (target_iff width M),fun h => shift_exclusion J h.2⟩

def npta (width : 3 ≤ J.width) (M : MachineRule Q G) : InputCode :=
  let x := alternating width (firstSpan J) M
  compileInput x.states x.table x.start

def machineNumber (width : 3 ≤ J.width) (M : MachineRule Q G) : ℕ :=
  numberInput (npta width M)

theorem npta_exact (width : 3 ≤ J.width) (M : MachineRule Q G) (t : Tree Bool) :
    inputLanguage (npta width M) t ↔ output J M t := by
  let x := alternating width (firstSpan J) M
  exact (compile_input x.states x.table x.start t).trans (x.spec t)

theorem machine_number (width : 3 ≤ J.width) (M : MachineRule Q G) :
    NumericalIndex J (machineNumber width M) ↔ Halts M := by
  let x := alternating width (firstSpan J) M
  have eq := funext (fun t => propext (x.spec t))
  exact (numeric_compilation x.states x.table x.start).trans
    (by rw [eq]; exact (output_exact width M).1)

theorem generated_minima (width : 3 ≤ J.width) (M : MachineRule Q G) :
    let x := alternating width (firstSpan J) M
    let y := alternating width (secondSpan J) M
    let L := inputLanguage (npta width M)
    (∀ t, Accept x.test x.start t ↔ L t) ∧ (∀ t, Accept y.test y.start t ↔ L t) ∧
      ¬ Recognizes (up J) L ∧ (Recognizes J L ↔ Halts M) ∧
      (Minimum L J.width ↔ Halts M) ∧ (Minimum L (J.width+1) ↔ ¬ Halts M) := by
  intro x y L
  have eq : L = output J M := funext (fun t => propext (npta_exact width M t))
  rw [eq]
  obtain ⟨iffJ,no⟩ := output_exact width M
  have high := count_bound (fixed_language x)
  have low : ∀ m < J.width, ¬ AtMost (output J M) m := fun _ lt p => no (fewer p lt)
  have fit : AtMost (output J M) J.width ↔ Halts M :=
    ⟨fun h => iffJ.mp ((either_band (J := J) h).resolve_right no),
      fun h => count_bound (iffJ.mpr h)⟩
  refine ⟨x.spec,y.spec,no,iffJ,⟨fun m => fit.mp m.1,fun h => ⟨fit.mpr h,low⟩⟩,
    ⟨fun m h => m.2 _ (Nat.lt_succ_self _) (fit.mpr h),fun n => ⟨high,?_⟩⟩⟩
  intro i lt p
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|l
  · exact n (fit.mp p)
  · exact low _ l p

end Compile
end Index
