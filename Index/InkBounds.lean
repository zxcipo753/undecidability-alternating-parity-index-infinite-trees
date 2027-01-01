module
public import Index.InkLower
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1000000
variable {J K G : Band} {X Y D Q A : Type}

theorem short_certificates [Fintype A] {V : Bool → Tree A → Prop} (reg : ∀ i, Regular (V i)) :
    ∃ (D : Type) (_ : Fintype D) (C : Certificates A D V),
      ∀ i, Recognizes coPair (C.correct i) := by
  unfold Regular Recognizes at reg
  choose K S fin B q ok using reg
  let C := certify K B q ok
  have small : ∀ i, Recognizes coPair (C.correct i) := by
    intro i
    let a : Pair coPair true := ⟨⟨0,by decide⟩,⟨1,by decide⟩,by decide,rfl⟩
    let row := fun t : Tape A K S => t.2 i
    let T := traceTest (B i) Prod.fst row a
    have h : Recognizes coPair (Accept T none) :=
      ⟨_,inferInstance,T,none,fun _ => Iff.rfl⟩
    exact iff_language (inter (root_letter coPair (fun d => (row d (q i)).1)) h)
      (fun _ => ⟨fun e => check_trace (a := a) (B := B i) (row := row) (letter := Prod.fst)
        rfl e.1 e.2,fun e => ⟨e.1,build_trace e⟩⟩)
  exact ⟨_,inferInstance,C,small⟩

variable [Fintype X] [Fintype D] {U : Page K X → Prop} {V : Bool → Page K X → Prop}
    (C : Certificates (Ink K X) D V) (loc : Port K X D → Addr)

theorem input_tests (width : 3 ≤ J.width) (nm : NoMeet U V)
    (test : OrderedLanguage below J U) (ok : ∀ i, Recognizes coPair (C.correct i)) :
    Inputs bitStep J (reading loc C U) :=
  ⟨fun _ _ w => w.1,fun _ => reports_good C nm _,
    display_order loc K (record_test test),
    display_order loc K (honest_test C (fun i => fit_pair rfl width (ok i))),
    fun i => display_order loc K (differs_test C J i)⟩

theorem positive_low (width : 3 ≤ J.width) (high : 3 ≤ K.width)
    (nm : NoMeet U V) (test : OrderedLanguage below J U)
    (ok : ∀ i, Recognizes coPair (C.correct i))
    (feasible : ∃ Y, (∀ i, OrderedLanguage below J (Y i)) ∧ Covers U V Y) :
    PositiveLetter J (codedBit (playOn (reading loc C U))) := by
  obtain ⟨Y,h,w⟩ := feasible
  exact coded_positive (bit_order.mp (forecast_game (input_tests C loc width nm test ok) width high
    (fun t i => record (Y i) (panel loc t))
    (fun i => display_order loc _ (record_test (h i))) (fun _ => cover_accurate C h w _)))

theorem ordinary_low (width : 3 ≤ J.width) (high : 3 ≤ K.width)
    (nm : NoMeet U V) (test : OrderedLanguage below J U)
    (ok : ∀ i, Recognizes coPair (C.correct i)) :
    Recognizes J (codedBit (playOn (reading loc C U))) := by
  let r := reading loc C U
  have h := input_tests C loc width nm test ok
  have v : Inputs (· = ·) J r :=
    ⟨fun _ _ a => congrArg Prod.fst a,h.sound,ordinary_order.mp (ordered_forget h.dom),
     ordinary_order.mp (ordered_forget h.check),fun i => ordinary_order.mp (ordered_forget (h.diff i))⟩
  have n : Recognizes J (fun t => ¬ (r t).checks) :=
    fit_pair rfl width (complement (ordered_forget (display_order loc K (honest_test C ok))))
  exact coded_ordinary (ordered_forget (forecast_game v width high (fun t => plain (r t))
    (fun i => ordered_or (ordinary_order.mp n) (v.diff (!i)))
    (fun t => plain_accurate (h.sound t))))

theorem positive_high {V : Bool → Page (up G) X → Prop} {U : Page (up G) X → Prop}
    (C : Certificates (Ink (up G) X) D V) (loc : Port (up G) X D → Addr)
    (high : 3 ≤ G.width) (nm : NoMeet U V) (test : OrderedLanguage below (up (up G)) U)
    (ok : ∀ i, Recognizes coPair (C.correct i)) :
    PositiveLetter G (codedBit (playOn (reading loc C U))) :=
  coded_positive (bit_order.mp (ordered_lower_two
    (upper_game (input_tests C loc high nm test ok) high)))

theorem binary_component [Fintype Q] [Fintype A] (width : 3 ≤ J.width)
    (lt : J.width < G.width) (M : MachineRule Q A) :
    ∃ P : Tree Bool → Prop, Recognizes J P ∧ PositiveLetter G P ∧
      (Halts M → PositiveLetter J P) ∧ (¬ Halts M → ¬ PositiveLetter (up G) P) := by
  have high : 3 ≤ G.width := by omega
  let K := up G
  obtain ⟨S,f,E,ok⟩ := short_certificates (signed_ink_regular K M)
  have nm : NoMeet (UnionInk K Q A) (SignedInk K M) := rendered_no_meet K M
  let place := plug K (Glyph Q A) S
  have u := union_ordered width K Q A
  refine ⟨_,ordinary_low E place width high nm u ok,
    positive_high E place high nm (union_ordered (J := up K) high K Q A) ok,
    fun h => positive_low E place width high nm u ok (ink_cover (K := K) width high M h),?_⟩
  intro n
  exact no_low E (signed_sub K M) nm (union_ordered (J := K) high K Q A)
    (mt (ink_cover_iff (K := K) high M).mp n)

theorem prescribed_minima [Fintype Q] [Fintype A] (width : 3 ≤ J.width)
    (lt : J.width < G.width) (M : MachineRule Q A) :
    ∃ L : Tree Bool → Prop, UpwardBits L ∧ Recognizes J L ∧ Minimum L J.width ∧
      PositiveLetter G L ∧ (PositiveLetter J L ↔ Halts M) ∧
      (PositiveMinimum L J.width ↔ Halts M) ∧ (PositiveMinimum L G.width ↔ ¬ Halts M) := by
  obtain ⟨P,o,h,y,n⟩ := binary_component width lt M
  exact ⟨_,selector_bounds M lt o h y n⟩

end Cost
end Index
