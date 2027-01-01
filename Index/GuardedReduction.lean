module
public import Index.GuardedMonotone
public import Index.PositiveSynthesis
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

open Branching

def readModal (n : ℕ) (h : AtBand J n) : Modal J Bool Empty :=
  let t := sized (decodeTable listBool n)
    ((hasBand_iff _ false J n).mp (Bool.and_eq_true _ _ |>.mp ((at_band _ _).mpr h)).2)
  letI := t.states.eq
  toFormula t.table listBool t.states t.start

theorem read_modal (n : ℕ) (h : AtBand J n) :
    Index.numbered Empty.elim (readModal n h) ∧
      ∀ t, meaning t (readModal n h) Empty.elim [] ↔ meaningOf listBool n t := by
  let u := sized (decodeTable listBool n)
    ((hasBand_iff _ false J n).mp (Bool.and_eq_true _ _ |>.mp ((at_band _ _).mpr h)).2)
  let _ := u.states.eq
  obtain ⟨a,e⟩ := formula_correct u.table listBool u.states u.start
  exact ⟨a,fun t => (e t).trans (u.spec t)⟩

def HasRank (K : Band) (fin : Bool) (p : Mu J Unit Unit Empty) :=
  ∃ q : Mu K Unit Unit Empty, q.ranked Empty.elim ∧ FrameEquivalent true fin q p

def LeastRank (n : ℕ) (fin : Bool) (p : Mu J Unit Unit Empty) :=
  (∃ K, K.width = n ∧ HasRank K fin p) ∧ ∀ K, K.width < n → ¬ HasRank K fin p

theorem guarded_minimum (n : ℕ) (h : AtBand J n) (fin : Bool)
    (a : Recognizes K (meaningOf listBool n)) (m : Minimum (meaningOf listBool n) K.width) :
    LeastRank K.width fin (Branching.blank (readModal n h)) := by
  obtain ⟨u,e⟩ := read_modal n h
  exact ⟨⟨K,rfl,(blank_index fin u e).mpr a⟩,fun I l v =>
    m.2 I.width l (count_bound ((blank_index fin u e).mp v))⟩

theorem binary_frame_pair (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i, ∃ h : WidthPromise J (f i),
      let a := Branching.blank (readModal (f i).1 h.1)
      let b := Branching.blank (readModal (f i).2 h.2.1)
      a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ ∀ fin,
        FrameEquivalent true fin a b ∧ (p i ↔ HasRank J fin a) ∧
        ¬ HasRank (up J) fin a ∧ (p i ↔ LeastRank J.width fin a) ∧
        (¬ p i ↔ LeastRank (J.width+1) fin a) := by
  obtain ⟨f,c,t⟩ := width_hard width p hp
  refine ⟨f,c,fun i => ⟨(t i).1,?_⟩⟩
  intro a b
  obtain ⟨u,e⟩ := read_modal _ (t i).1.1
  obtain ⟨v,g⟩ := read_modal _ (t i).1.2.1
  have eq := (t i).1.2.2.1
  have no := (t i).1.2.2.2.1
  have r := (t i).2.1.trans (two_widths (t i).1.1 no).1
  have m : Recognizes (larger J) (meaningOf listBool (f i).1) :=
    (match_exists _ _).mp ⟨_,(match_spec _ _ _).mpr ⟨(t i).1.1,rfl⟩⟩
  refine ⟨blank_rank u,blank_rank v,fun fin =>
    ⟨blank_agree (fun w => (e w).trans ((Iff.of_eq (congrFun eq w)).trans (g w).symm)) fin,
      r.trans (blank_index fin u e).symm,fun s => no ((blank_index fin u e).mp s),?_,?_⟩⟩
  · refine ⟨fun l => guarded_minimum _ _ _ (r.mp l) ((t i).2.1.mp l),?_⟩
    rintro ⟨⟨K,bk,z⟩,_⟩
    apply r.mpr
    have k := count_bound ((blank_index fin u e).mp z)
    rw [bk] at k
    exact (either_band k).resolve_right no
  · exact ⟨fun l => guarded_minimum _ _ _ m ((t i).2.2.mp l),
      fun l y => l.2 J (Nat.lt_succ_self _) ((blank_index fin u e).mpr (r.mp y))⟩

theorem binary_frame_positive (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, ∃ h : IncreasingCode J (f i),
      let a := Branching.marked (readModal (f i) h.1)
      a.ranked Empty.elim ∧ ∀ fin, FrameIncreasing true fin a ∧
        (p i ↔ ∃ q : Mu J Unit Bool Empty, q.ranked Empty.elim ∧ q.positive (· ≤ ·) ∧
          FrameEquivalent true fin q a) := by
  obtain ⟨f,c,t⟩ := positive_hard width p hp
  refine ⟨f,c,fun i => ⟨(t i).1,?_⟩⟩
  obtain ⟨u,e⟩ := read_modal _ (t i).1.1
  exact ⟨marked_rank u,fun fin => ⟨marked_monotone fin _ e (t i).1.2,
    (t i).2.2.2.1.trans (marked_index fin u e).symm⟩⟩

end Uniform
end Effective
end Index
