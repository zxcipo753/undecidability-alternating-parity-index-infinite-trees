module
public import Index.OrderedMachines
@[expose] public section
namespace Index
namespace OrderedGraph
open SyntaxCode Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 1800000

variable {J G : Band} {binary fin : Bool} {n k : ℕ}

/-- The four minima of a pointed property, with the positive cost recorded separately. -/
def FrameCosts (binary fin : Bool) (n k : ℕ) (a : Mu J Unit Bool Empty) :=
  MinimumWidth binary n false fin a ∧ MinimumBlocks binary n false fin a ∧
  MinimumWidth binary k true fin a ∧ MinimumBlocks binary k true fin a

/-- Transport every candidate, including the exclusions below each minimum. -/
theorem transport_costs {a : Mu J Unit Bool Empty} {b : Mu G Unit Bool Empty}
    (e : FrameEquivalent binary fin b a) (h : FrameCosts binary fin n k a) :
    FrameCosts binary fin n k b := by
  have equiv (I : Band) (q : Mu I Unit Bool Empty) :
      FrameEquivalent binary fin q a ↔ FrameEquivalent binary fin q b :=
    ⟨fun t X M c x => (t X M c x).trans (e X M c x).symm,
     fun t X M c x => (t X M c x).trans (e X M c x)⟩
  have band (I : Band) (p : Bool) :
      InBand binary I p fin a ↔ InBand binary I p fin b := by
    unfold InBand
    exact exists_congr fun q => and_congr_right fun _ => and_congr_right fun _ => equiv I q
  have depth (m : ℕ) (p : Bool) :
      AtDepth binary m p fin a ↔ AtDepth binary m p fin b := by
    unfold AtDepth
    exact exists_congr fun I => exists_congr fun q =>
      and_congr_right fun _ => and_congr_right fun _ => equiv I q
  simpa only [FrameCosts, MinimumWidth, MinimumBlocks, band, depth] using h

/-- The two supplied syntax numbers, with all restrictions imposed on this same pair. -/
def CostPair (J G : Band) (binary fin : Bool) (k : ℕ) (z : Duo) :=
  ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
    number listBool (· ≤ ·) a = z.1 ∧ number listBool (· ≤ ·) b = z.2 ∧
    a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧
    FrameEquivalent binary fin b a ∧ FrameIncreasing binary fin a ∧ FrameIncreasing binary fin b ∧
    FrameCosts binary fin J.width k a ∧ FrameCosts binary fin J.width k b

/-- Reading the first code in its fixed band determines the positive minimum uniquely. -/
theorem cost_disjoint (lt : J.width < G.width) {z : Duo}
    (low : CostPair J G binary fin J.width z) (high : CostPair J G binary fin G.width z) : False := by
  obtain ⟨a,_,ea,_,_,_,_,_,_,_,ha,_⟩ := low
  obtain ⟨q,_,eq,_,_,_,_,_,_,_,hq,_⟩ := high
  obtain rfl := SyntaxCode.unique listBool (· ≤ ·) q a (eq.trans ea.symm)
  obtain ⟨I,w,v⟩ := ha.2.2.1.1
  exact hq.2.2.1.2 I (w.symm ▸ lt) v

/-- The pair is chosen before the finite-model restriction. -/
def CostOutput (J G : Band) (binary : Bool) (z : Duo) (P : Prop) :=
  ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
    number listBool (· ≤ ·) a = z.1 ∧ number listBool (· ≤ ·) b = z.2 ∧
    a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧ ∀ fin,
      FrameIncreasing binary fin a ∧ FrameEquivalent binary fin b a ∧
      MinimumWidth binary J.width false fin a ∧ MinimumBlocks binary J.width false fin a ∧
      (P → MinimumBlocks binary J.width true fin a) ∧
      (¬ P → MinimumBlocks binary G.width true fin a) ∧
      (P ↔ InBand binary J true fin a) ∧
      (P ↔ MinimumWidth binary J.width true fin a) ∧
      (¬ P ↔ MinimumWidth binary G.width true fin a)

theorem cost_witnesses {z : Duo} {P : Prop} (h : CostOutput J G binary z P) :
    ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
      number listBool (· ≤ ·) a = z.1 ∧ number listBool (· ≤ ·) b = z.2 ∧
      a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧ ∀ fin,
        FrameEquivalent binary fin b a ∧ FrameIncreasing binary fin a ∧ FrameIncreasing binary fin b ∧
        (P ↔ InBand binary J true fin a) ∧
        FrameCosts binary fin J.width (if P then J.width else G.width) a ∧
        FrameCosts binary fin J.width (if P then J.width else G.width) b := by
  obtain ⟨a,b,ea,eb,ra,rb,pos,hf⟩ := h
  refine ⟨a,b,ea,eb,ra,rb,pos,fun fin => ?_⟩
  obtain ⟨inc,e,w,d,lo,hi,t,l,u⟩ := hf fin
  have c : FrameCosts binary fin J.width (if P then J.width else G.width) a := by
    by_cases y : P
    · rw [ite_eq_left y]
      exact ⟨w,d,l.mp y,lo y⟩
    · rw [ite_eq_right y]
      exact ⟨w,d,u.mp y,hi y⟩
  exact ⟨e,inc,fun _ M N _ r s => positive_interp (· ≤ ·) M N r s b pos Empty.elim,
    t,c,transport_costs e c⟩

/-- Hardness holds even when both codes are given and all four minima are promised. -/
theorem costframes_undecidable (width : 3 ≤ J.width) (lt : J.width < G.width)
    (binary fin : Bool) :
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z,
      (CostPair J G binary fin J.width z ∨ CostPair J G binary fin G.width z) →
      (D z ↔ CostPair J G binary fin J.width z) := by
  apply no_promised_decider
  intro p hp
  have family : ∃ f : ℕ → Duo, Computable f ∧ ∀ i, CostOutput J G binary (f i) (p i) := by
    cases binary
    · exact unrestricted_gap width lt p hp
    · exact paired_chains width lt p hp
  obtain ⟨f,r,o⟩ := family
  refine ⟨f,r,fun i => ?_⟩
  obtain ⟨a,b,ea,eb,ra,rb,pos,h⟩ := cost_witnesses (o i)
  obtain ⟨e,ma,mb,_,ca,cb⟩ := h fin
  have c : CostPair J G binary fin (if p i then J.width else G.width) (f i) :=
    ⟨a,b,ea,eb,ra,rb,pos,e,ma,mb,ca,cb⟩
  by_cases y : p i
  · rw [ite_eq_left y] at c
    exact ⟨Or.inl c,fun _ => c,fun _ => y⟩
  · rw [ite_eq_right y] at c
    exact ⟨Or.inr c,fun t => (y t).elim,fun l => (cost_disjoint lt l c).elim⟩

/-- Corollary 11.3. The construction even allows independent lower endpoints. -/
theorem costframes (width : 3 ≤ J.width) (lt : J.width < G.width) (binary : Bool) :
    (∃ f : ℕ → Duo, Computable f ∧ ∀ (S T : Type) (s : Listing S) (t : Listing T)
      (M : MachineRule S T),
      let z := f (Effective.Uniform.code (machine s t M))
      ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
        number listBool (· ≤ ·) a = z.1 ∧ number listBool (· ≤ ·) b = z.2 ∧
        a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧ ∀ fin,
          FrameEquivalent binary fin b a ∧ FrameIncreasing binary fin a ∧ FrameIncreasing binary fin b ∧
          (Halts M ↔ InBand binary J true fin a) ∧
          FrameCosts binary fin J.width (if Halts M then J.width else G.width) a ∧
          FrameCosts binary fin J.width (if Halts M then J.width else G.width) b) ∧
    ∀ fin, ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z,
      (CostPair J G binary fin J.width z ∨ CostPair J G binary fin G.width z) →
      (D z ↔ CostPair J G binary fin J.width z) := by
  obtain ⟨f,c,h⟩ := prescribed_frame_gap width lt binary
  exact ⟨⟨f,c,fun S T s t M => cost_witnesses (J := J) (G := G) (binary := binary)
    (z := f (Effective.Uniform.code (machine s t M))) (P := Halts M) (h S T s t M)⟩,
    costframes_undecidable width lt binary⟩

end OrderedGraph
end Index
