module
public import Index.Promises
@[expose] public section
namespace Index
namespace Effective
open Compile
variable {J K : Band} {U : Board J → Prop} {V : Bool → Board J → Prop}

noncomputable def combined (U : Board J → Prop) (v : ∀ i, Presentation (V i)) :=
  total (J := J) (listedDecode (boards J) (evidenceList (boards J) v) U (evidenceSystem v))

theorem combined_iff (w : 3 ≤ J.width) (u : FixedTable J U) (v : ∀ i, Presentation (V i))
    (sub : ∀ i t, V i t → U t) (dis : ∀ t, V false t → ¬ V true t) :
    Recognizes J (combined U v) ↔ Feasible J U V := by
  let al := boards J
  let dl := evidenceList al v
  let r := listedDecode (J := J) al dl U (evidenceSystem v)
  have h := effective_comparisons w al u v sub dis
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
    exact implement_total w id (fun _ => rfl)
      (fixed_language (bottomCode al dl u (evidenceTests w v)))
      (fixed_language (topCode al dl u (evidenceTests w v))) t k

noncomputable def binaryUnion (U : Board J → Prop) (v : ∀ i, Presentation (V i)) :=
  let d := unpackWord (boards J) (pad J)
  tag (fun t => combined U v (d t)) (fun t => W (J := J) (d t))

def unionTable (w : 3 ≤ J.width) (s : Span J K) (u : FixedTable J U)
    (v : ∀ i, Presentation (V i)) (dis : ∀ t, V false t → ¬ V true t) :
    FixedTable K (binaryUnion U v) := by
  let al := boards J
  let d := totalCode w s al (evidenceList al v) u (evidenceTests w v) dis
  exact tagTable (binaryTable al (pad J) d) (binaryTable al (pad J) (embedTable s (fixedGame J)))

theorem binary_union_exact (w : 3 ≤ J.width) (u : FixedTable J U)
    (v : ∀ i, Presentation (V i)) (sub : ∀ i t, V i t → U t)
    (dis : ∀ t, V false t → ¬ V true t) :
    (Recognizes J (binaryUnion U v) ↔ Feasible J U V) ∧
      ¬ Recognizes (up J) (binaryUnion U v) := by
  unfold binaryUnion
  dsimp only
  rw [tag_exact,tag_exact,binary_exact,binary_exact,binary_exact,binary_exact]
  exact ⟨(and_iff_left (game_test J)).trans (combined_iff w u v sub dis),
    fun h => shift_exclusion J h.2⟩

def givenU {p : Trio} (h : ValidCover J p) : FixedTable J (meaningOf (boards J) p.1) :=
  sized _ ((hasBand_iff _ (pad J) _ _).mp (((right_band J _).mpr h.1).2))

def givenV (J : Band) (p : Trio) (i : Bool) := decodeTable (boards J) (sides p.2 i)

theorem given_dis {p : Trio} (h : ValidCover J p) (t : Board J) :
    meaningOf (boards J) (sides p.2 false) t → ¬ meaningOf (boards J) (sides p.2 true) t :=
  fun a b => h.2.1.2 t b a

def decodedOutput (w : 3 ≤ J.width) (s : Span J K) (p : Trio) (h : ValidCover J p) :=
  number listBool (forgetBand (unionTable w s (givenU h) (givenV J p) (given_dis h)))

theorem decoded_valid (w : 3 ≤ J.width) (s : Span J K) (p : Trio) (h : ValidCover J p) :
    (∃ d, readNumber listBool (decodedOutput w s p h) = some d ∧ d.band = K) ∧
    meaningOf listBool (decodedOutput w s p h) =
      binaryUnion (meaningOf (boards J) p.1) (givenV J p) := by
  unfold decodedOutput
  exact ⟨⟨_,read_number _ _,rfl⟩,meaning_number _ _⟩

theorem decoded_pair (w : 3 ≤ J.width) (p : Trio) (h : ValidCover J p) :
    let a := decodedOutput w (firstSpan J) p h
    let b := decodedOutput w (secondSpan J) p h
    let L := meaningOf listBool a
    L = meaningOf listBool b ∧ ¬ Recognizes (up J) L ∧
    (AlternatingIndex J a ↔ CoverProblem (boards J) J p) ∧
    (Minimum L J.width ↔ CoverProblem (boards J) J p) ∧
    (Minimum L (J.width+1) ↔ ¬ CoverProblem (boards J) J p) := by
  intro a b L
  have ea := (decoded_valid w (firstSpan J) p h).2
  have eb := (decoded_valid w (secondSpan J) p h).2
  have eq : L = binaryUnion (meaningOf (boards J) p.1) (givenV J p) := ea
  have yes : (Recognizes J L ↔ CoverProblem (boards J) J p) ∧ ¬ Recognizes (up J) L := by
    rw [eq]
    exact binary_union_exact w (givenU h) (givenV J p) h.2.2 (given_dis h)
  have high : AtMost L (J.width+1) := by
    rw [eq]
    exact count_bound (fixed_language (unionTable w (firstSpan J) (givenU h) (givenV J p) (given_dis h)))
  have low : ∀ m < J.width, ¬ AtMost L m := fun _ lt t => yes.2 (fewer t lt)
  have fit : AtMost L J.width ↔ CoverProblem (boards J) J p :=
    ⟨fun t => yes.1.mp ((either_band (J := J) t).resolve_right yes.2),
     fun t => count_bound (yes.1.mpr t)⟩
  refine ⟨ea.trans eb.symm,yes.2,yes.1,⟨fun m => fit.mp m.1,fun t => ⟨fit.mpr t,low⟩⟩,
    ⟨fun m t => m.2 _ (Nat.lt_succ_self _) (fit.mpr t),fun n => ⟨high,?_⟩⟩⟩
  intro i lt t
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|l
  · exact n (fit.mp t)
  · exact low _ l t

theorem decoder_to_nd (w : 3 ≤ J.width) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ p (h : ValidCover J p),
      let a := decodedOutput w (firstSpan J) p h
      agreeND a (f a) ∧ (NumericalIndex J (f a) ↔ CoverProblem (boards J) J p) := by
  obtain ⟨f,c,e⟩ := to_nondeterministic
  refine ⟨f,c,?_⟩
  intro p h a
  refine ⟨e a,?_⟩
  obtain ⟨d,v,m⟩ := e a
  have r : Recognizes J (meaningOf listBool a) ↔ CoverProblem (boards J) J p :=
    (decoded_pair w p h).2.2.1
  simp [NumericalIndex,v,← m,r]

end Effective
end Index
