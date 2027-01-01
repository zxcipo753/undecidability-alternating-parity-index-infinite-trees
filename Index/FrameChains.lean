module
public import Index.LocalGap
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
open Effective Effective.Uniform Compile
set_option maxHeartbeats 1800000
variable {J : Band} {A I Q V : Type} {S : I → Type}

open Branching
variable {G K : Band}

def FrameChain (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ (G : Band) (q : Mu G Unit Bool Empty), Blocks n Empty.elim q ∧
    (b = true → q.positive (· ≤ ·)) ∧ FrameEquivalent true fin q p

def FrameMinimum (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  FrameChain n b fin p ∧ ∀ m < n, ¬ FrameChain m b fin p

theorem frame_minimum {b fin : Bool} {p : Mu K Unit Bool Empty}
    (h : Cost.admits J b fin p) (bad : ¬ Cost.admits (up J) b fin p) :
    FrameMinimum J.width b fin p := by
  obtain ⟨q,r,y,e⟩ := h
  refine ⟨⟨_,q,ranked_blocks _ _ r Empty.elim (fun v => v.elim),y,e⟩,?_⟩
  rintro m l ⟨_,x,t,k,u⟩
  obtain ⟨a,d,f,g⟩ := frame_blocks (K := up J) l x t
  exact bad ⟨a,d,fun z => (f _).mpr (k z),
    fun _ M i z => (g _ _ _ M i z).trans (u _ M i z)⟩

theorem chain_bounds (width : 3 ≤ J.width) (lt : J.width < G.width)
    (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, ∃ a : Mu J Unit Bool Empty,
      treeNum a = f i ∧ a.ranked Empty.elim ∧ ∀ fin,
        FrameIncreasing true fin a ∧ Cost.least J.width false fin a ∧
        FrameMinimum J.width false fin a ∧
        (p i → FrameMinimum J.width true fin a) ∧ (¬ p i → FrameMinimum G.width true fin a) ∧
       
        Cost.admits G true fin a ∧ (p i ↔ Cost.admits J true fin a) ∧
        (p i ↔ Cost.least J.width true fin a) ∧ (¬ p i ↔ Cost.least G.width true fin a) := by
  obtain ⟨f,c,w⟩ := Cost.local_gap width lt p hp
  obtain ⟨u,r,t⟩ := marked_output J
  refine ⟨_,r.comp (Computable.fst.comp c),fun i => ?_⟩
  obtain ⟨v,o,e,m,y,s,l,lo,hi,_⟩ := w i
  obtain ⟨a,ea,k,h⟩ := t _ v.1
  have high : PositiveLetter G (meaningOf listBool (f i).1) := by
    obtain ⟨d,b,g,z⟩ := o
    rw [e,← g]
    exact ⟨_,inferInstance,matrixTest (same listBool) d.bits,d.start,z,
      fun t => by simp [meaningOf,b]; rfl⟩
  have low : Recognizes J (meaningOf listBool (f i).1) :=
    (match_exists _ _).mp ⟨_,(match_spec _ _ _).mpr ⟨v.1,rfl⟩⟩
  refine ⟨_,ea,marked_rank k,fun fin => ⟨marked_monotone fin _ h v.2,
    ⟨⟨J,rfl,(Cost.marked_ordinary fin k h).mpr low⟩,fun I b z =>
      m.2 _ b (count_bound ((Cost.marked_ordinary fin k h).mp z))⟩,
    frame_minimum ((Cost.marked_ordinary fin k h).mpr low) (mt (Cost.marked_ordinary fin k h).mp lo),
    fun z => frame_minimum ((Cost.marked_ordered fin k h).mpr (y.mp z))
      (mt (Cost.marked_ordered fin k h).mp (fun r => lo (ordered_forget (letter_order.mpr r)))),
    fun z => frame_minimum ((Cost.marked_ordered fin k h).mpr high)
      (mt (Cost.marked_ordered fin k h).mp (hi z)),
    (Cost.marked_ordered fin k h).mpr high,y.trans (Cost.marked_ordered fin k h).symm,
    ⟨fun z => Cost.ordered_minimum fin k h (y.mp z) (s.mp z),?_⟩,
    ⟨fun z => Cost.ordered_minimum fin k h high (l.mp z),
      fun z t => z.2 J lt ((Cost.marked_ordered fin k h).mpr (y.mp t))⟩⟩⟩
  rintro ⟨⟨I,e',z⟩,_⟩
  by_contra bad
  exact (l.mp bad).2 I.width (e'.symm ▸ lt) (positive_count ((Cost.marked_ordered fin k h).mp z))

theorem paired_chains (width : 3 ≤ J.width) (lt : J.width < G.width)
    (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i, ∃ (a : Mu J Unit Bool Empty) (b : Mu G Unit Bool Empty),
      number listBool (· ≤ ·) a = (f i).1 ∧ number listBool (· ≤ ·) b = (f i).2 ∧
      a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧ ∀ fin,
        FrameIncreasing true fin a ∧ FrameEquivalent true fin b a ∧
        Cost.least J.width false fin a ∧
        FrameMinimum J.width false fin a ∧
        (p i → FrameMinimum J.width true fin a) ∧ (¬ p i → FrameMinimum G.width true fin a) ∧
        (p i ↔ Cost.admits J true fin a) ∧
        (p i ↔ Cost.least J.width true fin a) ∧ (¬ p i ↔ Cost.least G.width true fin a) := by
  obtain ⟨f,c,t⟩ := chain_bounds width lt p hp
  let ok := fun i k => check listBool (· ≤ ·) G true k &&
    equivalentN listBool false true G J k (f i)
  have r : ComputablePred (fun z : Duo => ok z.1 z.2 = true) :=
    ComputablePred.computable_iff.mpr ⟨_,Primrec.and.to_comp.comp
      ((check_rec _ _ _ _).to_comp.comp .snd)
      ((equivalent_rec _ _ _ _ _).to_comp.comp .snd (c.comp .fst)),rfl⟩
  have yes (i : ℕ) : ∃ k, ok i k = true := by
    obtain ⟨a,e,na,w⟩ := t i
    obtain ⟨b,nb,hb,v⟩ := (w false).2.2.2.2.2.1
    refine ⟨treeNum b,(Bool.and_eq_true _ _).mpr
      ⟨(checked _ _ _ _ _).mpr ⟨b,rfl,nb,hb⟩,?_⟩⟩
    rw [← e]
    exact (equivalent_spec _ _ _ _ _ nb na).mpr v
  have g := Computable.find r yes
  refine ⟨_,c.pair g,fun i => ?_⟩
  obtain ⟨a,e,na,w⟩ := t i
  obtain ⟨s,v⟩ := (Bool.and_eq_true _ _).mp (Nat.find_spec (yes i))
  obtain ⟨b,d,nb,hb⟩ := (checked _ _ _ _ _).mp s
  refine ⟨a,b,e,d,na,nb,hb rfl,fun fin =>
    ⟨(w fin).1,?_,(w fin).2.1,(w fin).2.2.1,(w fin).2.2.2.1,(w fin).2.2.2.2.1,(w fin).2.2.2.2.2.2⟩⟩
  rw [← e,← d] at v
  exact (equivalent_spec _ _ _ _ _ nb na).mp v

end SyntaxCode
end Index

