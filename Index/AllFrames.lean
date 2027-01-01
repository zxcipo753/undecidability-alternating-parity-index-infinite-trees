module
public import Index.FrameReduction
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform SerialProof
open scoped Classical
set_option maxHeartbeats 3000000
variable {J : Band}

theorem unrestricted_modal_index (width : 3 ≤ J.width) (fin : Bool) :
    Complete (GeneralIndex listUnit Eq false fin J) := by
  have hard : ∀ p : ℕ → Prop, REPred p → p ≤₀ GeneralIndex listUnit Eq false fin J := by
    intro p hp
    obtain ⟨f,c,t⟩ := frame_outputs width p hp
    have r : Primrec (fun z : Trio => Effective.Uniform.code (coordinates (larger J),z.2.1)) := by routine
    refine ⟨_,r.to_comp.comp c,fun i => ?_⟩
    obtain ⟨_,x,y,_,u,_,_,n,_,z⟩ := t i
    have e : coded listUnit Eq x = Effective.Uniform.code (coordinates (larger J),(f i).2.1) := by rw [coded,u]
    rw [← e,general_membership _ _ _ _ _ x n]
    simpa [Expressible,admitsBlank] using (z fin).2.2.2.2.1
  exact ⟨general_re listUnit () Eq _ _ _,hard,hard_undecidable hard⟩

def SerialPair (J : Band) (fin : Bool) (z : Duo) :=
  ∃ (a : Mu (larger J) Unit Unit Empty) (b : Mu (larger (up J)) Unit Unit Empty),
    number listUnit Eq a = z.1 ∧ number listUnit Eq b = z.2 ∧
    a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ FrameEquivalent false fin a b ∧
    (minimumBlank J.width fin a ∨ minimumBlank (J.width+1) fin a)

def SerialLower (J : Band) (fin : Bool) (z : Duo) :=
  ∃ a : Mu (larger J) Unit Unit Empty, number listUnit Eq a = z.1 ∧ minimumBlank J.width fin a

theorem unrestricted_pair (width : 3 ≤ J.width) (fin : Bool) :
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z, SerialPair J fin z → (D z ↔ SerialLower J fin z) := by
  apply no_promised_decider
  intro p hp
  obtain ⟨f,r,t⟩ := frame_outputs width p hp
  refine ⟨_,Computable.snd.comp r,fun i => ?_⟩
  obtain ⟨_,a,b,_,ea,eb,_,na,nb,z⟩ := t i
  obtain ⟨_,v,_,_,_,l,u⟩ := z fin
  refine ⟨⟨a,b,ea,eb,na,nb,v,(em _).imp l.mp u.mp⟩,
    fun h => ⟨a,ea,l.mp h⟩,?_⟩
  rintro ⟨q,eq,y⟩
  obtain rfl := unique listUnit Eq q a (eq.trans ea.symm)
  exact l.mpr y

theorem unrestricted_positive (width : 3 ≤ J.width) (fin : Bool) :
    Complete (PositiveProblem false fin J) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
      ∀ k, MonotoneInput false fin J k → (D k ↔ Problem listBool (· ≤ ·) false fin J J true k) := by
  have red : ∀ p : ℕ → Prop, REPred p → ∃ f : ℕ → ℕ, Computable f ∧ ∀ i,
      MonotoneInput false fin J (f i) ∧ (p i ↔ Problem listBool (· ≤ ·) false fin J J true (f i)) := by
    intro p hp
    obtain ⟨f,r,h⟩ := frame_outputs width p hp
    refine ⟨_,Computable.fst.comp r,fun i => ?_⟩
    obtain ⟨a,_,_,e,_,_,n,_,_,z⟩ := h i
    refine ⟨⟨_,e,n,(z fin).1⟩,?_⟩
    rw [← e,membership _ _ _ _ _ _ a n]
    rw [(z fin).2.2.2.1]
    simp only [posAt,SerialProof.Ready,Expressible,true_implies,and_assoc]
  have hard : ∀ p : ℕ → Prop, REPred p → p ≤₀ PositiveProblem false fin J := by
    intro p hp
    obtain ⟨f,r,h⟩ := red p hp
    exact ⟨f,r,fun i => (h i).2.trans (and_iff_right (h i).1).symm⟩
  exact ⟨⟨positive_problem_re _ _ _,hard,hard_undecidable hard⟩,no_promised_decider red⟩


theorem modal_index_all (width : 3 ≤ J.width) (binary fin : Bool) :
    Complete (GeneralIndex listUnit Eq binary fin J) := by
  cases binary
  · exact unrestricted_modal_index width fin
  · exact bounded_modal_index width fin

theorem positive_all (width : 3 ≤ J.width) (binary fin : Bool) :
    Complete (PositiveProblem binary fin J) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
      ∀ k, MonotoneInput binary fin J k → (D k ↔ Problem listBool (· ≤ ·) binary fin J J true k) := by
  cases binary
  · exact unrestricted_positive width fin
  · exact binary_positive_complete width fin

end SyntaxCode
end Index
