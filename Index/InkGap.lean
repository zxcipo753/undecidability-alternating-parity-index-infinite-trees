module
public import Index.InkSource
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

theorem conditional_bounds {P : Tree Bool → Prop} (p : Prop) (lt : J.width < G.width)
    (ordinary : Recognizes J P) (high : PositiveLetter G P)
    (yes : p → PositiveLetter J P)
    (no : ¬ p → ¬ PositiveLetter (up G) P) :
    let L := selectRoots P (positiveGame J)
    UpwardBits L ∧ Recognizes J L ∧ Minimum L J.width ∧ PositiveLetter G L ∧
      (PositiveLetter J L ↔ p) ∧ (PositiveMinimum L J.width ↔ p) ∧
      (PositiveMinimum L G.width ↔ ¬ p) := by
  intro L
  have a : Recognizes J L := select_ordinary.mpr
    ⟨ordinary,ordered_forget (letter_order.mpr (game_positive J))⟩
  have b : PositiveLetter G L :=
    select_positive.mpr ⟨high,positive_fewer (positive_count (game_positive J)) lt⟩
  have low : ∀ i < J.width, ¬ AtMost L i := fun _ l h =>
    game_strict J (select_ordinary.mp (fewer (J := up J) h l)).2
  have small : p → PositiveLetter J L :=
    fun h => select_positive.mpr ⟨yes h,game_positive J⟩
  have bound : ∀ i < G.width, PositiveCount L i → p := by
    intro i l h
    by_contra z
    exact no z (select_positive.mp (positive_fewer (G := up G) h l)).1
  refine ⟨positive_increases b,a,⟨count_bound a,low⟩,b,
    ⟨fun h => bound _ lt (positive_count h),small⟩,
    ⟨fun h => bound _ lt h.1,fun h => ⟨positive_count (small h),
      fun i l t => low i l (ordinary_count t)⟩⟩,
    ⟨fun h u => h.2 _ lt (positive_count (small u)),
      fun h => ⟨positive_count b,fun i l t => h (bound i l t)⟩⟩⟩


theorem selected_bounds [Fintype X] (width : 3 ≤ J.width) (lt : J.width < G.width)
    (al : Listing (Ink (up G) X)) (bl : Listing (Base (up G) X))
    (v : ℕ → Twins (Ink (up G) X)) (n : ℕ) (p : Prop)
    {U : Page (up G) X → Prop} (test : ∀ H : Band, 3 ≤ H.width → OrderedLanguage below H U)
    (sub : ∀ i t, language al (v n i) t → U t)
    (nm : NoMeet U (fun i => language al (v n i)))
    (yes : p → ∃ Y, (∀ i, OrderedLanguage below J (Y i)) ∧
      Covers U (fun i => language al (v n i)) Y)
    (no : (∃ Y, (∀ i, OrderedLanguage below (up G) (Y i)) ∧
      Covers U (fun i => language al (v n i)) Y) → p) :
    let L := selected al bl v J U n
    UpwardBits L ∧ Recognizes J L ∧ Minimum L J.width ∧ PositiveLetter G L ∧
      (PositiveLetter J L ↔ p) ∧ (PositiveMinimum L J.width ↔ p) ∧
      (PositiveMinimum L G.width ↔ ¬ p) := by
  have high : 3 ≤ G.width := by omega
  let _ := enumerated (proofList al v n)
  let C := attest al v n
  let loc := address al bl v n
  have ok := trace_small (views al (v n))
  exact conditional_bounds p lt
    (ordinary_low C loc width high nm (test J width) ok)
    (positive_high C loc high nm (test _ high) ok)
    (fun h => positive_low C loc width high nm (test _ width) ok (yes h))
    (fun h => below_list C (sockets al bl v n).states loc (address_exact al bl v n)
      (sockets al bl v n).all sub nm (test _ high) (mt no h))

theorem prescribed_gap (width : 3 ≤ J.width) (lt : J.width < G.width)
    (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ n,
      let L := meaningOf listBool (f n).1
      IncreasingCode J (f n).1 ∧ OrderedCode G (f n).2 ∧
      L = meaningOf listBool (f n).2 ∧ Minimum L J.width ∧
      (p n ↔ PositiveLetter J L) ∧ (p n ↔ PositiveMinimum L J.width) ∧
      (¬ p n ↔ PositiveMinimum L G.width) := by
  obtain ⟨A,Q,fa,ia,fq,M,a,b,c,h⟩ := loaded_source p hp
  let K := up G
  let T := Glyph Q (Sheet A)
  let al : Listing (Ink K T) := ⟨Finset.univ.toList,by simp,inferInstance⟩
  let bl : Listing (Base K T) := ⟨Finset.univ.toList,by simp,inferInstance⟩
  let init := fun n => loaded M (a :: b :: List.replicate n c)
  obtain ⟨v,u,e⟩ := inputs_for_gap K al M a b c
  let U := UnionInk K Q (Sheet A)
  have high : 3 ≤ K.width := show 3 ≤ G.width by omega
  have nm (n : ℕ) : NoMeet U (fun i => language al (v n i)) := by
    rw [e]
    exact loaded_rendered_no_meet K M _ _
  have test (H : Band) (w : 3 ≤ H.width) : OrderedLanguage below H U :=
    union_ordered w K _ _
  have bounds (n : ℕ) := selected_bounds width lt al bl v n (p n) test
    (show ∀ i t, language al (v n i) t → U t by
      intro i
      rw [show language al (v n i) = _ from congrFun (e n) i]
      exact loaded_signed_sub K M _ _ i)
    (nm n)
    (by rw [e]; exact fun z => loaded_ink_cover width high M (init n) (n+2) rfl ((h n).mpr z))
    (by rw [e]; exact fun z => (h n).mp ((loaded_ink_cover_iff high M (init n) (n+2) rfl).mp z))
  obtain ⟨d,w⟩ := selected_ready al bl v high lt (test K high) nm
  have g := (serialize_rec listBool (larger K) d).to_comp.comp u
  have z := fun n => (serialized listBool (w n)).2
  obtain ⟨f,r,ef⟩ := synthesize_band (K := J) g
    (fun n => by rw [AlternatingIndex,z]; exact (bounds n).2.1)
  obtain ⟨k,s,ek⟩ := synthesize_positive (J := G) g
    (fun n => by rw [z]; exact (bounds n).2.2.2.1)
  refine ⟨_,r.pair s,fun n => ?_⟩
  obtain ⟨j,y⟩ := ef n
  obtain ⟨o,l⟩ := ek n
  obtain ⟨m,_,d',_,a',b',c'⟩ := bounds n
  dsimp only [IncreasingCode]
  rw [← y,← l,z]
  exact ⟨⟨j,m⟩,o,rfl,d',a'.symm,b'.symm,c'.symm⟩

theorem machine_gap (width : 3 ≤ J.width) (lt : J.width < G.width) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ (S T : Type) (s : Listing S) (t : Listing T)
      (M : MachineRule S T),
      let v := f (Effective.Uniform.code (machine s t M))
      let L := meaningOf listBool v.1
      IncreasingCode J v.1 ∧ OrderedCode G v.2 ∧ L = meaningOf listBool v.2 ∧
      Minimum L J.width ∧ (Halts M ↔ PositiveLetter J L) ∧
      (Halts M ↔ PositiveMinimum L J.width) ∧ (¬ Halts M ↔ PositiveMinimum L G.width) := by
  obtain ⟨f,r,e⟩ := prescribed_gap width lt terminal terminal_re
  refine ⟨f,r,fun S T s t M => ?_⟩
  obtain ⟨a,b,c,d,u,v,w⟩ := e (Effective.Uniform.code (machine s t M))
  have h := (machine_halts s t M).symm
  exact ⟨a,b,c,d,h.trans u,h.trans v,(not_congr h).trans w⟩


end Cost
end Index
