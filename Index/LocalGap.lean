module
public import Index.LocalMinima
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

open SyntaxCode

theorem local_gap (width : 3 ≤ J.width) (lt : J.width < G.width)
    (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ n,
      let L := meaningOf listBool (f n).1
      IncreasingCode J (f n).1 ∧ OrderedCode G (f n).2 ∧
      L = meaningOf listBool (f n).2 ∧ Minimum L J.width ∧
      (p n ↔ PositiveLetter J L) ∧ (p n ↔ PositiveMinimum L J.width) ∧
      (¬ p n ↔ PositiveMinimum L G.width) ∧
      (¬ Recognizes (up J) L) ∧ (¬ p n → ¬ PositiveLetter (up G) L) ∧
      LocalAndChain J.width false L ∧
      (p n → LocalAndChain J.width true L) ∧ (¬ p n → LocalAndChain G.width true L) := by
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
  obtain ⟨m,sml,d',big,a',b',c'⟩ := bounds n
  dsimp only [IncreasingCode]
  rw [← y,← l,z]
  have bad : ¬ Recognizes (up J) (selected al bl v J U n) :=
    fun x => game_strict J (select_ordinary.mp x).2
  have badPos : ¬ PositiveLetter (up J) (selected al bl v J U n) :=
    fun x => bad (ordered_forget (letter_order.mpr x))
  have exclusion : ¬ p n → ¬ PositiveLetter (up G) (selected al bl v J U n) := by
    intro z
    let _ := enumerated (proofList al v n)
    have sub : ∀ i t, language al (v n i) t → U t := by
      intro i
      rw [show language al (v n i) = _ from congrFun (e n) i]
      exact loaded_signed_sub K M _ _ i
    have no : ¬ ∃ Y, (∀ i, OrderedLanguage below K (Y i)) ∧
        Covers U (fun i => language al (v n i)) Y := by
      rw [e]
      exact fun g' => z ((h n).mp ((loaded_ink_cover_iff high M (init n) (n+2) rfl).mp g'))
    intro pos
    exact below_list (attest al v n) (sockets al bl v n).states (address al bl v n)
      (address_exact al bl v n) (sockets al bl v n).all sub (nm n) (test K high)
      no (select_positive.mp pos).1
  refine ⟨⟨j,m⟩,o,rfl,d',a'.symm,b'.symm,c'.symm,bad,exclusion,
    exact_measures ((ordinary_def _).mpr sml) (mt (ordinary_def _).mp bad),
    fun z => exact_measures ((ordered_def _).mpr (a'.mpr z)) (mt (ordered_def _).mp badPos),
    fun z => exact_measures ((ordered_def _).mpr big) (mt (ordered_def _).mp (exclusion z))⟩

end Cost
end Index

