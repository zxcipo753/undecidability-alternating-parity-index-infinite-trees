module
public import Index.NumericReductions
public import Index.CostBounds
@[expose] public section
namespace Index
namespace Compile
variable {A Q Y : Type} {J : Band} {V : Bool → Tree A → Prop}

theorem negative_evidence (width : 3 ≤ J.width) (v : ∀ i, Presentation (V i)) (i : Bool) :
    Recognizes J (fun t => ¬ (evidenceSystem v).correct i t) := by
  let _ := enumerated (v i).states
  let a : Pair coPair true := ⟨⟨0,by decide⟩,⟨1,by decide⟩,by decide,rfl⟩
  let row := fun t : Evidence v => unpackRow (t.2 i)
  let T := traceTest (v i).test Prod.fst row a
  have h : Recognizes coPair (Accept T none) :=
    ⟨_,inferInstance,T,none,fun _ => Iff.rfl⟩
  have small : Recognizes coPair ((evidenceSystem v).correct i) :=
    iff_language (inter (root_letter coPair (fun d => (row d (v i).start).1)) h)
      (fun _ => ⟨fun e => check_trace (a := a) (B := (v i).test) (row := row)
        (letter := Prod.fst) rfl e.1 e.2,fun e => ⟨e.1,build_trace e⟩⟩)
  exact fit_pair rfl width (complement small)

def positiveStage (J : Band) (n i : ℕ) := positiveSearch J (decodeTable listBool n) i

theorem positive_stage (J : Band) (n : ℕ) :
    (∃ i, positiveStage J n i = true) ↔ PositiveLetter J (meaningOf listBool n) :=
  positive_search _ _

variable [Listable Q] [Listable Y]

noncomputable def visibleTarget (J : Band) (M : MachineRule Q Y) :=
  let v := signedCode J M
  let _ := enumerated (evidenceList (listing _) v)
  codedBit (exposed (J := J) (prescribed J M) (evidenceSystem v))

theorem visible_bounds (width : 3 ≤ J.width) (M : MachineRule Q Y) :
    Recognizes J (visibleTarget J M) ∧ PositiveLetter (larger J) (visibleTarget J M) ∧
    (PositiveLetter J (visibleTarget J M) ↔ Halts M) := by
  let v := signedCode J M
  let _ := enumerated (evidenceList (listing _) v)
  let C := evidenceSystem v
  have ok : ∀ i, Recognizes J (C.correct i) := fun i => fixed_language (evidenceTests width v i)
  have base := prescribed_test width M
  have sub := forced_sub J M
  have dis := forced_disjoint J M
  refine ⟨coded_ordinary (exposed_ordinary width base ok (negative_evidence width v) dis),
    coded_positive (exposed_upper width base ok dis),?_⟩
  exact ⟨fun p => (prescribed_iff width M).mp (exposed_lower C base sub dis p),
    fun h => coded_positive (positive_lift C ((total_iff width base ok sub dis).mpr
      ((prescribed_iff width M).mpr h)))⟩

theorem visible_minima (width : 3 ≤ J.width) (M : MachineRule Q Y) :
    let L := selectRoots (visibleTarget J M) (positiveGame J)
    UpwardBits L ∧ Recognizes J L ∧ Minimum L J.width ∧ PositiveLetter (larger J) L ∧
      (PositiveLetter J L ↔ Halts M) ∧ (PositiveMinimum L J.width ↔ Halts M) ∧
      (PositiveMinimum L (J.width+1) ↔ ¬ Halts M) := by
  obtain ⟨a,b,c⟩ := visible_bounds width M
  have ord : Recognizes J (selectRoots (visibleTarget J M) (positiveGame J)) :=
    select_ordinary.mpr ⟨a,ordered_forget (letter_order.mpr (game_positive J))⟩
  have high := select_positive.mpr ⟨b,letter_order.mp
    (ordered_widen (letter_order.mpr (game_positive J)))⟩
  have eq := select_positive.trans ((and_iff_left (game_positive J)).trans c)
  intro L
  have no : ¬ Recognizes (up J) L := fun t => game_strict J (select_ordinary.mp t).2
  have low : ∀ m < J.width, ¬ AtMost L m := fun _ lt t => no (fewer t lt)
  have fit : PositiveCount L J.width ↔ Halts M :=
    ⟨fun h => eq.mp (positive_fit h no),fun h => positive_count (eq.mpr h)⟩
  refine ⟨positive_increases high,ord,⟨count_bound ord,low⟩,high,eq,
    ⟨fun m => fit.mp m.1,fun h => ⟨fit.mpr h,fun i lt t => low i lt (ordinary_count t)⟩⟩,
    ⟨fun m h => m.2 _ (Nat.lt_succ_self _) (fit.mpr h),fun n => ⟨positive_count high,?_⟩⟩⟩
  intro i lt p
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|l
  · exact n (fit.mp p)
  · exact low _ l (ordinary_count p)

end Compile
end Index
