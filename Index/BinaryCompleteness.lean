module
public import Index.GuardNumbers
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

open Branching

theorem least_blank (fin : Bool) {p : Modal J Bool Empty} (np : numbered Empty.elim p)
    {H : Tree Bool → Prop} (e : ∀ t, meaning t p Empty.elim [] ↔ H t)
    (a : Recognizes K H) (m : Minimum H K.width) :
    LeastRank K.width fin (Branching.blank p) :=
  ⟨⟨K,rfl,(blank_index fin np e).mpr a⟩,fun I l v =>
    m.2 I.width l (count_bound ((blank_index fin np e).mp v))⟩

theorem pair_output (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i,
      ∃ (a : Mu (larger J) Unit Unit Empty) (b : Mu (larger (up J)) Unit Unit Empty),
        number listUnit Eq a = (f i).1 ∧ number listUnit Eq b = (f i).2 ∧
        a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ ∀ fin,
        FrameEquivalent true fin a b ∧ (p i ↔ HasRank J fin a) ∧
        ¬ HasRank (up J) fin a ∧ (p i ↔ LeastRank J.width fin a) ∧
        (¬ p i ↔ LeastRank (J.width+1) fin a) := by
  obtain ⟨g,c,t⟩ := width_hard width p hp
  obtain ⟨l,cl,L⟩ := blank_output (larger J)
  obtain ⟨r,cr,R⟩ := blank_output (larger (up J))
  refine ⟨_,(cl.comp (Computable.fst.comp c)).pair (cr.comp (Computable.snd.comp c)),fun i => ?_⟩
  obtain ⟨a,ea,na,sa⟩ := L _ (t i).1.1
  obtain ⟨b,eb,nb,sb⟩ := R _ (t i).1.2.1
  have eq := (t i).1.2.2.1
  have no := (t i).1.2.2.2.1
  have yes := (t i).2.1.trans (two_widths (t i).1.1 no).1
  have m : Recognizes (larger J) (meaningOf listBool (g i).1) :=
    (match_exists _ _).mp ⟨_,(match_spec _ _ _).mpr ⟨(t i).1.1,rfl⟩⟩
  refine ⟨Branching.blank a,Branching.blank b,ea,eb,blank_rank na,blank_rank nb,fun fin =>
    ⟨blank_agree (fun w => (sa w).trans ((Iff.of_eq (congrFun eq w)).trans (sb w).symm)) fin,
      yes.trans (blank_index fin na sa).symm,fun s => no ((blank_index fin na sa).mp s),?_,?_⟩⟩
  · refine ⟨fun v => least_blank fin na sa (yes.mp v) ((t i).2.1.mp v),?_⟩
    rintro ⟨⟨K,bk,z⟩,_⟩
    apply yes.mpr
    have k := count_bound ((blank_index fin na sa).mp z)
    rw [bk] at k
    exact (either_band k).resolve_right no
  · exact ⟨fun v => least_blank fin na sa m ((t i).2.2.mp v),
      fun v y => v.2 J (Nat.lt_succ_self _) ((blank_index fin na sa).mpr (yes.mp y))⟩

theorem binary_complete (width : 3 ≤ J.width) (fin : Bool) :
    Complete (Problem listUnit Eq true fin (larger J) J false) := by
  have hard : ∀ p : ℕ → Prop, REPred p → p ≤₀ Problem listUnit Eq true fin (larger J) J false := by
    intro p hp
    obtain ⟨f,r,t⟩ := pair_output width p hp
    refine ⟨_,Computable.fst.comp r,fun i => ?_⟩
    obtain ⟨a,b,ea,_,na,_,z⟩ := t i
    rw [← ea,membership _ _ _ _ _ _ a na]
    simpa [Expressible,HasRank] using (z fin).2.1
  exact ⟨problem_re listUnit () Eq _ _ _ _ _,hard,hard_undecidable hard⟩

def PairPromise (J : Band) (fin : Bool) (z : Duo) :=
  ∃ (a : Mu (larger J) Unit Unit Empty) (b : Mu (larger (up J)) Unit Unit Empty),
    number listUnit Eq a = z.1 ∧ number listUnit Eq b = z.2 ∧
    a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ FrameEquivalent true fin a b ∧
    (LeastRank J.width fin a ∨ LeastRank (J.width+1) fin a)

def LowerWidth (J : Band) (fin : Bool) (z : Duo) :=
  ∃ a : Mu (larger J) Unit Unit Empty, number listUnit Eq a = z.1 ∧ LeastRank J.width fin a

theorem paired_undecidable (width : 3 ≤ J.width) (fin : Bool) :
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z, PairPromise J fin z → (D z ↔ LowerWidth J fin z) := by
  apply no_promised_decider
  intro p hp
  obtain ⟨f,r,t⟩ := pair_output width p hp
  refine ⟨f,r,fun i => ?_⟩
  obtain ⟨a,b,ea,eb,na,nb,z⟩ := t i
  obtain ⟨v,_,_,l,u⟩ := z fin
  refine ⟨⟨a,b,ea,eb,na,nb,v,(em _).imp l.mp u.mp⟩,
    fun h => ⟨a,ea,l.mp h⟩,?_⟩
  rintro ⟨q,eq,y⟩
  obtain rfl := unique listUnit Eq q a (eq.trans ea.symm)
  exact l.mpr y

theorem increasing_output (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, ∃ a : Mu J Unit Bool Empty,
      number listBool (· ≤ ·) a = f i ∧ a.ranked Empty.elim ∧ ∀ fin,
        FrameIncreasing true fin a ∧ (p i ↔ ∃ q : Mu J Unit Bool Empty,
          q.ranked Empty.elim ∧ q.positive (· ≤ ·) ∧ FrameEquivalent true fin q a) := by
  obtain ⟨g,c,t⟩ := positive_hard width p hp
  obtain ⟨u,r,h⟩ := marked_output J
  refine ⟨_,r.comp c,fun i => ?_⟩
  obtain ⟨a,ea,na,sa⟩ := h _ (t i).1.1
  exact ⟨_,ea,marked_rank na,fun fin => ⟨marked_monotone fin _ sa (t i).1.2,
    (t i).2.2.2.1.trans (marked_index fin na sa).symm⟩⟩

theorem binary_positive_complete (width : 3 ≤ J.width) (fin : Bool) :
    Complete (PositiveProblem true fin J) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
      ∀ k, MonotoneInput true fin J k → (D k ↔ Problem listBool (· ≤ ·) true fin J J true k) := by
  have red : ∀ p : ℕ → Prop, REPred p → ∃ f : ℕ → ℕ, Computable f ∧ ∀ i,
      MonotoneInput true fin J (f i) ∧ (p i ↔ Problem listBool (· ≤ ·) true fin J J true (f i)) := by
    intro p hp
    obtain ⟨f,r,h⟩ := increasing_output width p hp
    refine ⟨f,r,fun i => ?_⟩
    obtain ⟨a,e,n,z⟩ := h i
    refine ⟨⟨_,e,n,(z fin).1⟩,?_⟩
    rw [← e,membership _ _ _ _ _ _ a n]
    simpa only [Expressible,true_implies] using (z fin).2
  have hard : ∀ p : ℕ → Prop, REPred p → p ≤₀ PositiveProblem true fin J := by
    intro p hp
    obtain ⟨f,r,h⟩ := red p hp
    exact ⟨f,r,fun i => (h i).2.trans (and_iff_right (h i).1).symm⟩
  exact ⟨⟨positive_problem_re _ _ _,hard,hard_undecidable hard⟩,no_promised_decider red⟩

end SyntaxCode
end Index
