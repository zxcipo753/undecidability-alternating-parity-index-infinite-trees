module
public import Index.InkNumbers
public import Index.VisibleDevices
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

open Mark
variable {D : Type} {V : Bool → Page K X → Prop} {U : Page K X → Prop}
    (C : Certificates (Ink K X) D V)


variable (ls : List (Port K X D)) (loc : Port K X D → Addr)
  (probe_eq : ∀ i (t : Board K), subtree t (loc i) = probe i ls t)
  (all : ∀ i, i ∈ ls)
noncomputable def sensed (t : Board K) (u : Addr) (i : Port K X D) :=
  W (probe i ls (subtree t (true::slot u)))

noncomputable def behind (U : Page K X → Prop) (t : Board K) :=
  reply (report C U (fun u i => sensed ls t u i))

include probe_eq in
theorem behind_visible (t : Board K) :
    playOn (reading loc C U) (visible W t) ↔ total (behind C ls U) t := by
  have e : ∀ u, panel loc (subtree (visible W t) (true::slot u)) =
      fun v i => sensed ls (subtree t (true::slot u)) v i := by
    intro u
    funext v i
    apply propext
    change decide (W (subtree t _)) = true ↔ _
    rw [decide_eq_true_eq,sensed,← probe_eq,descend_twice,descend_twice]
  simp only [playOn,reading,e]
  rfl

include probe_eq all in
theorem below_list (sub : ∀ i x, V i x → U x) (nm : NoMeet U V)
    (test : OrderedLanguage below K U)
    (no : ¬ ∃ Y, (∀ i, OrderedLanguage below K (Y i)) ∧ Covers U V Y) :
    ¬ PositiveLetter K (codedBit (playOn (reading loc C U))) := by
  intro h
  have a := substitute_positive (positive_pullback h) (game_test K)
  obtain ⟨S,f,B,q,e⟩ := iff_language a (behind_visible C ls loc probe_eq)
  obtain ⟨l,r,lose,win,p⟩ := simultaneous (fun _ : Unit => B)
  let L : Layout (Line K X D) (Letter K) :=
    ⟨fun _ => pad K,fun _ => pad K,fun x => hub (pad K) (fun i => if x i then r else l) ls⟩
  let showSide := fun x => encode L x
  have read : ∀ x, behind C ls U (showSide x) = reply (report C U x) := by
    intro x
    have eq : (fun u i => sensed ls (showSide x) u i) = x := by
      funext u i
      unfold sensed showSide
      rw [encode_side]
      simp only [L,probe_hub _ _ _ _ (all i)]
      split <;> simp_all
    rw [behind,eq]
  have mono : ∀ x y, subset x y → ∀ j, Accept B j (L.side x) → Accept B j (L.side y) := by
    intro x y m
    apply hub_mono
    intro i w
    by_cases b : x i
    · simp only [ite_eq_left b,ite_eq_left (m i b)]
      exact id
    · simp only [ite_eq_right b]
      split
      · exact p () w
      · exact id
  have step : ∀ x y, (∀ u, subset (x u) (y u)) → VectorLE B (showSide x) (showSide y) := by
    intro x y m j
    unfold showSide
    rw [← collapse_exact,← collapse_exact]
    apply increasing
    exact fun z _ => collapse_mono B L (x z.1) (y z.1) rfl rfl (mono _ _ (m _)) _ _
  let w := fun j x => Accept B j (showSide (unmarked ∘ x))
  have tests : ∀ j, OrderedLanguage below K (w j) := by
    intro j
    refine ⟨S,f,collapse B (reindex L unmarked),j,?_,?_⟩
    · intro i x y g P
      exact collapse_mono B (reindex L unmarked) x y rfl rfl (mono _ _ (unmarked_order g)) i P
    · intro x
      rw [collapse_exact,encode_reindex]
  obtain ⟨u,d,m⟩ := ordered_triple below sub test no w tests
  choose t v g using m
  obtain ⟨c,z,b,k⟩ := clean_sides C sub nm u d t v
  let s : Mark → Board K
    | .free => showSide (unmarked ∘ u)
    | .stop => showSide (certsOnly c)
    | .force i => showSide (filled (t i) c)
  have dec : ∀ j, behind C ls U (s j) = .letter j := by
    rintro (_|_|i) <;> simp only [s,read,z,b,k]
  apply (positive K).2
  refine ⟨S,f,collapse B (attach s),q,collapse_order ?_,fun x y => ?_⟩
  · rintro j (rfl|rfl) i q'
    · intro y
      apply step (unmarked ∘ t i) (filled (t i) c) _ q' (g i q' y)
      rintro a (x|⟨v,w⟩)
      · cases x <;> exact id
      · intro impossible
        cases impossible
    · apply step (certsOnly c) (filled (t i) c)
      rintro a (x|⟨v,w⟩)
      · cases x <;> rintro ⟨_,h,_⟩ <;> cases h
      · exact id
  · rw [collapse_exact,e,normal_total dec]

end Cost
end Index
