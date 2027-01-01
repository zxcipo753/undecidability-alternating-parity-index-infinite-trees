module
public import Index.PositiveCoding
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A D Q : Type} [Fintype A] [Fintype D]

noncomputable def directSlot (J : Band) (i : Bit A D) (t : Tree (Letter J × Bool)) :=
  (t (probePath i Finset.univ.toList)).2 = true

noncomputable def innerSide (A D : Type) [Fintype A] [Fintype D] (t : Tree (Letter J × Bool)) :
    Side A D :=
  let p := fun v => (sample (directSlot (A := A) (D := D) J) t v).2
  ⟨fun v a => p v (.inl a),fun i v d => p v (.inr (i,d))⟩

theorem side_address (t : Tree (Letter J × Bool)) (u : Addr) :
    innerSide (J := J) A D (subtree t (true::slot u)) = querySide A D (Prod.snd ∘ t) u := by
  unfold innerSide querySide
  simp only [sample,directSlot,subtree,queryPath,List.append_assoc,Function.comp_apply]

variable [Fintype Q]

theorem lift_inner (B : Machine J Q) (l h : Board J) (pair : VectorLE B l h) (q : Q) :
    OrderedLanguage bitStep J (fun t => Accept B q (pack l h (innerSide (J := J) A D t))) := by
  let T := pull (collapse B (layout A D l h)) (Prod.snd : Signals (Letter J × Bool) (Bit A D) → _)
  have m : MonotoneInput T := by
    intro r a p z P le
    apply collapse_mono B (layout A D l h) p z rfl rfl
    apply hub_mono
    intro i w
    by_cases y : p i
    · simp only [ite_eq_left y,ite_eq_left (le i y)]; exact id
    · simp only [ite_eq_right y]
      split
      · exact pair w
      · exact id
  have ok : ∀ i : Bit A D, OrderedLanguage bitStep J (directSlot J i) :=
    fun i => ordered_address bitStep J (fun z => z.2 = true) (fun _ _ e _ => e.2.2) _
  apply ordered_iff (ordered_queries T q m (fun _ _ _ _ _ _ => id) ok)
  intro t
  have eq : tracks (innerSide (J := J) A D t) = Prod.snd ∘ sample (directSlot J) t := by
    funext v i
    cases i <;> rfl
  unfold pack
  rw [← collapse_exact,eq]
  rfl

def outerLayout (J : Band) : Layout (Letter J × Board J) (Letter J) :=
  ⟨Prod.fst,fun _ => pad J,Prod.snd⟩

def readSide (B : Machine J Q) : Test J (Signals (Letter J × Bool) Q) Q where
  delta q a P := ∃ s, (∀ i, Accept B i s → a.2 i) ∧
    (collapse B (outerLayout J)).delta q (a.1.1,s) P
  mono _ _ _ _ m := fun ⟨s,h,e⟩ => ⟨s,h,(collapse B (outerLayout J)).mono _ _ _ _ m e⟩

omit [Fintype Q] in
theorem read_side_exact (B : Machine J Q) (q : Q) (t : Tree (Letter J × Bool))
    (s : Tree (Letter J × Bool) → Board J) :
    Accept (readSide B) q (sample (fun i y => Accept B i (s y)) t) ↔
      Accept B q (encode (outerLayout J)
        (fun u => ((t (slot u)).1,s (subtree t (true::slot u))))) := by
  rw [← collapse_exact]
  apply embed (run_bound _ _) id Function.injective_id _ ([],q)
  intro z P
  let y := s (subtree t (true::slot z.1))
  constructor
  · exact fun e => ⟨y,fun _ => id,e⟩
  · rintro ⟨v,h,e⟩
    exact collapse_mono B (outerLayout J) ((t (slot z.1)).1,v) ((t (slot z.1)).1,y)
      rfl rfl h z.2 (exits J z.1 P) e

-- All accepting states of the original recognizer are compared
-- simultaneously before the marker games are replaced by visible bits.
theorem positive_lift {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    (C : Certificates A D V) (test : Recognizes J (total (J := J) (decoder U C))) :
    PositiveBitLanguage J (exposed (J := J) U C) := by
  obtain ⟨Q,f,B,q,e⟩ := test
  obtain ⟨l,h,lose,win,pair⟩ := simultaneous (fun _ : Unit => B)
  let s := fun t => pack l h (innerSide (J := J) A D t)
  have ok : ∀ i, OrderedLanguage bitStep J (fun y => Accept B i (s y)) :=
    lift_inner B l h (pair ())
  have m : MonotoneInput (readSide B) :=
    fun _ _ _ _ _ le ⟨v,a,k⟩ => ⟨v,fun i b => le _ (a i b),k⟩
  have outer := ordered_queries (readSide B) q m
    (fun _ a b r _ _ ⟨v,p,w⟩ => ⟨v,p,by rw [← r.1]; exact w⟩) ok
  apply bit_order.mp
  apply ordered_iff outer
  intro t
  let x := fun u => ((t (slot u)).1,s (subtree t (true::slot u)))
  let y := encode (outerLayout J) x
  have heads : skeleton y = skeleton (Prod.fst ∘ t) := funext (fun u => encode_head _ _ u)
  have sides : (fun u => decoder U C (subtree y (true::slot u))) =
      decode U C ∘ querySide A D (Prod.snd ∘ t) := by
    funext u
    unfold y decoder
    rw [encode_side]
    change decode U C (unpack A D (pack l h (innerSide (J := J) A D _))) = _
    rw [unpack_pack lose win,side_address]
    rfl
  refine (read_side_exact B q t s).trans ((e y).trans ?_)
  change exposedGame (skeleton y) (fun u => decoder U C (subtree y (true::slot u))) ↔ _
  rw [heads,sides]
  rfl

theorem positive_machine_iff {G : Type} [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) (C : Certificates (Letter J) D (forcedTerms M (tags J)))
    (ok : ∀ i, Recognizes J (C.correct i)) :
    let H := codedBit (exposed (J := J) (prescribed J M) C)
    (∀ s t, (∀ u, s u = true → t u = true) → H s → H t) ∧
      (PositiveLetter J H ↔ Halts M) := by
  have low := positive_machine_lower width M C
  refine ⟨low.1,low.2,fun halt => ?_⟩
  exact coded_positive (positive_lift C ((total_iff width (prescribed_test width M) ok
    (forced_sub J M) (forced_disjoint J M)).mpr ((prescribed_iff width M).mpr halt)))

end Index
