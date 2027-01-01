module
public import Index.OrderedInstance
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open SyntaxCode Effective Effective.Uniform Compile Branching
theorem unrestricted_gap (width : 3 ≤ J.width) (lt : J.width < G.width)
    (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i, ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
      number listBool (· ≤ ·) a = (f i).1 ∧ number listBool (· ≤ ·) b = (f i).2 ∧
      a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧ ∀ fin,
        FrameIncreasing false fin a ∧ FrameEquivalent false fin b a ∧
        Least J.width false fin a ∧
        ChainLeast J.width false fin a ∧
        (p i → ChainLeast J.width true fin a) ∧ (¬ p i → ChainLeast G.width true fin a) ∧
        (p i ↔ Admits J true fin a) ∧
        (p i ↔ Least J.width true fin a) ∧ (¬ p i ↔ Least G.width true fin a) := by
  obtain ⟨f,c,t⟩ := gap_family width lt p hp
  let ok := fun i k => check listBool (· ≤ ·) G true k &&
    equivalentN listBool false false G J k (f i)
  have r : ComputablePred (fun z : Duo => ok z.1 z.2 = true) :=
    ComputablePred.computable_iff.mpr ⟨_,Primrec.and.to_comp.comp
      ((check_rec _ _ _ _).to_comp.comp .snd)
      ((equivalent_rec _ _ _ _ _).to_comp.comp .snd (c.comp .fst)),rfl⟩
  have yes (i : ℕ) : ∃ k, ok i k = true := by
    obtain ⟨a,e,na,w⟩ := t i
    obtain ⟨b,nb,hb,v⟩ := (w false).2.2.2.2.2.1
    refine ⟨treeNum b,(Bool.and_eq_true _ _).mpr
      ⟨(SyntaxCode.checked _ _ _ _ _).mpr ⟨b,rfl,nb,hb⟩,?_⟩⟩
    rw [← e]
    exact (equivalent_spec _ _ _ _ _ nb na).mpr v
  have g := Computable.find r yes
  refine ⟨_,c.pair g,fun i => ?_⟩
  obtain ⟨a,e,na,w⟩ := t i
  obtain ⟨s,v⟩ := (Bool.and_eq_true _ _).mp (Nat.find_spec (yes i))
  obtain ⟨b,d,nb,hb⟩ := (SyntaxCode.checked _ _ _ _ _).mp s
  refine ⟨a,b,e,d,na,nb,hb rfl,fun fin =>
    ⟨(w fin).1,?_,(w fin).2.1,(w fin).2.2.1,(w fin).2.2.2.1,(w fin).2.2.2.2.1,(w fin).2.2.2.2.2.2⟩⟩
  rw [← e,← d] at v
  exact (equivalent_spec _ _ _ _ _ nb na).mp v

end OrderedGraph
end Index
