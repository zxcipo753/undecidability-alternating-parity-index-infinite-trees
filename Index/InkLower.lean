module
public import Index.InkGame
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

open Mark
variable {D : Type} {V : Bool → Page K X → Prop} {U : Page K X → Prop}
    (C : Certificates (Ink K X) D V)

def dots : Ink K X → Sym X → Prop
  | .inl _ => fun _ => False
  | .inr S => S

def line (z : Option (Ink K X)) (c : Bool → Option D) : Line K X D :=
  fun i => match i with
  | .inl (.inl a) => ∃ b, z = some b ∧ codeTag b = a
  | .inl (.inr j) => ∃ b, z = some b ∧ dots b j
  | .inr (i,d) => c i = some d

def unmarked (a : Ink K X) : Line K X D := line (some a) (fun _ => none)
def certsOnly (c : Bool → Tree D) : Bundle K X D :=
  fun u => line none (fun i => some (c i u))
def filled (x : Page K X) (c : Bool → Tree D) : Bundle K X D :=
  fun u => line (some (x u)) (fun i => some (c i u))

theorem line_clean (z : Option (Ink K X)) (c : Bool → Option D) :
    ¬ conflict (line z c) := by
  rintro (⟨a,b,⟨x,e,rfl⟩,⟨y,g,rfl⟩,n⟩|⟨i,a,b,p,q,n⟩)
  · exact n (congrArg _ (Option.some.inj (e.symm.trans g)))
  · exact n (Option.some.inj (Eq.trans (Eq.symm p) q))

theorem local_best (x : Ink K X) (c : Bool → Option D) :
    supports (line (some x) c) x ∧ ∀ y, supports (line (some x) c) y → below y x := by
  cases x with
  | inl a =>
    refine ⟨⟨_,rfl,rfl⟩,?_⟩
    rintro (b|S) p
    · obtain ⟨y,e,w⟩ := p
      cases e
      exact (Option.some.inj w).symm
    · obtain ⟨⟨y,e,w⟩,_⟩ := p
      cases e
      contradiction
  | inr S =>
    refine ⟨⟨⟨_,rfl,rfl⟩,fun i h => ⟨_,rfl,h⟩⟩,?_⟩
    rintro (b|T) p
    · obtain ⟨y,e,w⟩ := p
      cases e
      contradiction
    · intro i h
      obtain ⟨y,e,w⟩ := p.2 i h
      cases e
      exact w

theorem unmarked_order {a b : Ink K X} (m : below a b) :
    subset (unmarked (D := D) a) (unmarked b) := by
  rintro ((z|i)|⟨j,d⟩)
  · have e : codeTag a = codeTag b := by
      cases a <;> cases b <;> simp only [below] at m
      · rw [m]
      · rfl
    rintro ⟨x,h,l⟩
    cases h
    exact ⟨_,rfl,e.symm.trans l⟩
  · rintro ⟨x,h,l⟩
    cases h
    refine ⟨_,rfl,?_⟩
    cases a <;> cases b <;> simp only [below,dots] at m l ⊢
    exact m i l
  · exact id

theorem clean_sides (sub : ∀ i x, V i x → U x) (nm : NoMeet U V)
    (u : Page K X) (h : U u) (t : Bool → Page K X) (v : ∀ i, V i (t i)) :
    ∃ c : Bool → Tree D,
      reply (report C U (unmarked ∘ u)) = .letter free ∧
      reply (report C U (certsOnly c)) = .letter stop ∧
      ∀ i, reply (report C U (filled (t i) c)) = .letter (force i) := by
  choose c ok eq using fun i => C.complete i _ (v i)
  have full : ∀ z : Tree (Option (Ink K X)),
      honest C (fun w => line (z w) (fun i => some (c i w))) :=
    fun _ i => Or.inr ⟨c i,fun w => ⟨rfl,fun _ e => (Option.some.inj e).symm⟩,ok i⟩
  have f : record U (unmarked (D := D) ∘ u) :=
    Or.inr ⟨u,fun w => local_best _ _,h⟩
  have no : ¬ honest C (unmarked ∘ u) := by
    intro k
    rcases k false with ⟨_,b⟩|⟨x,r,_⟩
    · exact line_clean _ _ b
    · cases (r []).1
  have empty : ¬ record U (certsOnly c) := by
    rintro (⟨_,b⟩|⟨x,r,_⟩)
    · exact line_clean _ _ b
    · have p := (r []).1
      cases e : x [] <;> rw [e] at p <;> simp [certsOnly,supports,tag,line] at p
  refine ⟨c,?_,?_,?_⟩
  · simp [reply,report,f,no]
  · have a : honest C (certsOnly c) := full (fun _ => none)
    simp [reply,report,empty,a]
  intro i
  have b : record U (filled (t i) c) :=
    Or.inr ⟨t i,fun w => local_best _ _,sub _ _ (v i)⟩
  have a : honest C (filled (t i) c) := full (fun w => some (t i w))
  have same : ¬ differs C i (filled (t i) c) := by
    rintro (⟨_,z⟩|⟨w,j,d,l,k,n⟩)
    · exact line_clean _ _ z
    · have e : c i w = d := Option.some.inj k
      subst d
      apply n
      rw [show C.letter i (c i w) = t i w from congrFun (eq i) w]
      exact (local_best _ _).2 _ l
  have alt : differs C false (filled (t i) c) ∨ differs C true (filled (t i) c) :=
    reports_good C nm _ b a
  cases i
  · have r := alt.resolve_left same
    simp [reply,report,b,a,r,same]
  · simp [reply,report,b,a,same]

variable [Fintype X] [Fintype D]

noncomputable def plug (K : Band) (X D : Type) [Fintype X] [Fintype D] (i : Port K X D) :=
  probePath i Finset.univ.toList

noncomputable def hidden (U : Page K X → Prop) (t : Board K) :=
  reply (report C U (fun u i => bitAt t u i))

theorem hidden_visible (t : Board K) :
    playOn (reading (plug K X D) C U) (visible W t) ↔ total (hidden C U) t := by
  have e : ∀ u, panel (plug K X D) (subtree (visible W t) (true::slot u)) =
      fun v i => bitAt (subtree t (true::slot u)) v i := by
    intro u
    funext v i
    apply propext
    change decide (W (subtree t _)) = true ↔ _
    rw [decide_eq_true_eq,bitAt,← at_probe,descend_twice,descend_twice]
    simp [plug,List.append_assoc]
  simp only [playOn,reading,e]
  rfl

theorem no_low (sub : ∀ i x, V i x → U x) (nm : NoMeet U V)
    (test : OrderedLanguage below K U)
    (no : ¬ ∃ Y, (∀ i, OrderedLanguage below K (Y i)) ∧ Covers U V Y) :
    ¬ PositiveLetter K (codedBit (playOn (reading (plug K X D) C U))) := by
  intro h
  have a := substitute_positive (positive_pullback h) (game_test K)
  obtain ⟨S,f,B,q,e⟩ := iff_language a (hidden_visible C)
  obtain ⟨l,r,lose,win,p⟩ := simultaneous (fun _ : Unit => B)
  let L := layout (Option (Letter K) ⊕ Sym X) D l r
  let showSide := fun x => encode L x
  have read : ∀ x, hidden C U (showSide x) = reply (report C U x) := by
    intro x
    have eq : (fun u i => bitAt (showSide x) u i) = x := by
      funext u i
      unfold bitAt showSide
      rw [encode_side]
      simp only [L,layout,probe_hub _ _ _ _ (by simp : i ∈ Finset.univ.toList)]
      split <;> simp_all
    rw [hidden,eq]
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
  have dec : ∀ j, hidden C U (s j) = .letter j := by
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
