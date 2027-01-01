module
public import Index.OrderedGap
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open SyntaxCode Effective Effective.Uniform Compile Branching

def InBand (binary : Bool) (K : Band) (positiveOnly fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ q : Mu K Unit Bool Empty, q.ranked Empty.elim ∧
    (positiveOnly = true → q.positive (· ≤ ·)) ∧ FrameEquivalent binary fin q p

def MinimumWidth (binary : Bool) (k : ℕ) (positiveOnly fin : Bool) (p : Mu J Unit Bool Empty) :=
  (∃ K, K.width = k ∧ InBand binary K positiveOnly fin p) ∧
    ∀ K, K.width < k → ¬ InBand binary K positiveOnly fin p

def AtDepth (binary : Bool) (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ (I : Band) (q : Mu I Unit Bool Empty), Blocks n Empty.elim q ∧
    (b = true → q.positive (· ≤ ·)) ∧ FrameEquivalent binary fin q p

def MinimumBlocks (binary : Bool) (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  AtDepth binary n b fin p ∧ ∀ m < n, ¬ AtDepth binary m b fin p

theorem prescribed_frame_gap (width : 3 ≤ J.width) (lt : J.width < G.width)
    (binary : Bool) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ (S T : Type) (s : Listing S) (t : Listing T)
      (M : MachineRule S T),
      let v := f (Effective.Uniform.code (machine s t M))
      ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
        number listBool (· ≤ ·) a = v.1 ∧ number listBool (· ≤ ·) b = v.2 ∧
        a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧ ∀ fin,
          FrameIncreasing binary fin a ∧ FrameEquivalent binary fin b a ∧
          MinimumWidth binary J.width false fin a ∧
          MinimumBlocks binary J.width false fin a ∧
          (Halts M → MinimumBlocks binary J.width true fin a) ∧
          (¬ Halts M → MinimumBlocks binary G.width true fin a) ∧
          (Halts M ↔ InBand binary J true fin a) ∧
          (Halts M ↔ MinimumWidth binary J.width true fin a) ∧
          (¬ Halts M ↔ MinimumWidth binary G.width true fin a) := by
  cases binary
  · obtain ⟨f,r,e⟩ := unrestricted_gap width lt terminal terminal_re
    refine ⟨f,r,fun S T s t M => ?_⟩
    rw [← machine_halts s t M]
    exact e _
  · obtain ⟨f,r,e⟩ := SyntaxCode.paired_chains width lt terminal terminal_re
    refine ⟨f,r,fun S T s t M => ?_⟩
    rw [← machine_halts s t M]
    exact e _

end OrderedGraph
end Index
