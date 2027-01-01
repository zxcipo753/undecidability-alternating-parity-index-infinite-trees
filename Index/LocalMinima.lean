module
public import Index.DependencyBlocks
public import Index.TreeGaps
public import Index.ComponentWidth
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
set_option maxHeartbeats 1500000
variable {J K : Band} {A V : Type}

def colorsOnStates (B : Test J A V) (p : V → Color J) :=
  ∀ q a (P S : Atom J V → Prop),
    (∀ w, w.2.2 = p w.2.1 → P w → S w) → B.delta q a P → B.delta q a S

def LocalAt (n : ℕ) (R : A → A → Prop) (L : Tree A → Prop) :=
  ∃ (J : Band) (Q : Type) (_ : Fintype Q) (B : Test J A Q) (q : Q) (p : Q → Color J),
    colorsOnStates B p ∧ Nonempty (Components B n) ∧ OrderedTest R B ∧ ∀ t, Accept B q t ↔ L t

def duplicateColors (B : Test J A V) : Test J A (V × Color J) where
  delta q a P := B.delta q.1 a (fun w => P (w.1,w.2,w.2.2))
  mono _ _ _ _ h := B.mono _ _ _ _ (fun _ => h _)

theorem from_common {R : A → A → Prop} {L : Tree A → Prop}
    (h : OrderedLanguage R J L) : LocalAt J.width R L := by
  obtain ⟨Q,f,B,q,m,e⟩ := h
  let D := duplicateColors B
  let C : Components D J.width := {
    R := fun _ _ => True
    refl := fun _ => trivial
    trans := fun _ _ => trivial
    colors := fun _ => List.finRange _
    same := fun _ _ => rfl
    sorted := fun _ => List.pairwise_lt_finRange _
    bound := fun _ => by simp
    support := fun _ _ _ _ k => D.mono _ _ _ _ (fun w => k w trivial (by simp)) }
  refine ⟨J,_,inferInstanceAs (Fintype (Q × Color J)),D,(q,base J),Prod.snd,
    fun _ _ _ _ k => B.mono _ _ _ _ (fun _ => k _ rfl),⟨C⟩,
    fun _ _ _ y _ => m _ _ _ y _,fun t => ?_⟩
  exact (SerialProof.pull_game (H := run D t) (run_bound B t)
    (fun z => (z.1,z.2.1)) (fun _ _ => Iff.rfl) ([],q,base J)).trans (e t)

theorem local_to_common {n : ℕ} {R : A → A → Prop} {L : Tree A → Prop}
    (h : LocalAt n R L) (lt : n < J.width) : OrderedLanguage R J L := by
  obtain ⟨K,Q,f,B,q,_,_,⟨C⟩,m,e⟩ := h
  obtain ⟨D,a,b⟩ := component_compression C lt
  exact ⟨_,f,D,q,b _ m,fun t => (a q t).trans (e t)⟩

def ChainAt (n : ℕ) (b : Bool) (L : Tree Bool → Prop) :=
  ∃ (J : Band) (p : Directional J), Blocks n Empty.elim p ∧
    (b = true → p.positive (· ≤ ·)) ∧ denotes p = L

theorem chains_of_def {b : Bool} {L : Tree Bool → Prop}
    (h : Definable J b L) : ChainAt J.width b L := by
  obtain ⟨p,r,w,e⟩ := h
  exact ⟨_,p,ranked_blocks p _ r _ (fun v => v.elim),w,e⟩

theorem def_of_chains {n : ℕ} {b : Bool} {L : Tree Bool → Prop}
    (h : ChainAt n b L) (lt : n < J.width) : Definable J b L := by
  obtain ⟨K,p,r,w,rfl⟩ := h
  obtain ⟨q,k,_,o,_,e⟩ := reassign p _ r lt Empty.elim (fun v => v.elim)
  exact ⟨q,k,fun a => (o _).mpr (w a),funext fun t => by unfold denotes; rw [e]⟩

def LocalAndChain (n : ℕ) (b : Bool) (L : Tree Bool → Prop) :=
  let R := if b then letterStep else Eq
  LocalAt n R L ∧ ChainAt n b L ∧ ∀ k < n, ¬ LocalAt k R L ∧ ¬ ChainAt k b L

theorem exact_measures {b : Bool} {L : Tree Bool → Prop}
    (h : Definable J b L) (bad : ¬ Definable (up J) b L) : LocalAndChain J.width b L := by
  have iff (K : Band) : Definable K b L ↔ OrderedLanguage (if b then letterStep else Eq) K L := by
    cases b
    · exact (ordinary_def _).trans ordinary_order
    · exact (ordered_def _).trans letter_order.symm
  exact ⟨from_common ((iff _).mp h),chains_of_def h,fun _ lt =>
    ⟨fun v => bad ((iff _).mpr (local_to_common v lt)),fun v => bad (def_of_chains v lt)⟩⟩

theorem frame_blocks {n : ℕ} (lt : n < K.width) (p : Mu J Unit A Empty)
    (h : Blocks n Empty.elim p) :
    ∃ q : Mu K Unit A Empty, q.ranked Empty.elim ∧
      (∀ R, q.positive R ↔ p.positive R) ∧ ∀ binary fin, FrameEquivalent binary fin q p := by
  obtain ⟨q,k,_,w,e,_⟩ := reassign p _ h lt Empty.elim (fun v => v.elim)
  exact ⟨q,k,w,fun _ _ _ M _ _ => by rw [e _ M]⟩

end SyntaxCode
end Index
