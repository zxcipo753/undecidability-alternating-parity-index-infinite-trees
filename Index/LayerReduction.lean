module
public import Index.LayerTargets
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
open Effective Effective.Uniform Compile
set_option maxHeartbeats 1800000
variable {J : Band} {A I Q V : Type} {S : I → Type}

theorem width_measures (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ g : ℕ → Duo, Computable g ∧ ∀ n, WidthPromise J (g n) ∧
      (p n ↔ Minimum (meaningOf listBool (g n).1) J.width) ∧
      (¬ p n ↔ Minimum (meaningOf listBool (g n).1) (J.width+1)) ∧
      LocalAndChain J.width false (meaningOf listBool (g n).1) := by
  obtain ⟨f,r,h⟩ := cover_hard width p hp
  obtain ⟨a,k,e⟩ := Effective.Uniform.compile (target_ready width)
  have v := fun i => e _ (h i).1
  have high (i : ℕ) : AlternatingIndex (larger (up J)) (a (f i)) := by
    obtain ⟨_,c,b,_⟩ := v i
    rw [AlternatingIndex,b]
    exact (target_spec width c).2.2
  obtain ⟨b,s,w⟩ := synthesize_band (k.to_comp.comp r) high
  refine ⟨_,(k.to_comp.comp r).pair s,fun i => ?_⟩
  obtain ⟨lo,c,y,t⟩ := v i
  have no : ¬ AlternatingIndex (up J) (a (f i)) := by
    rw [AlternatingIndex,y]
    exact (target_spec width c).2.1
  obtain ⟨l,u⟩ := two_widths lo no
  have m : p i ↔ AlternatingIndex J (a (f i)) := by
    rw [AlternatingIndex,y]
    exact (h i).2.trans (t.trans (target_spec width c).1.symm)
  refine ⟨⟨lo,(w i).1,(w i).2,no,(em _).imp l.mpr u.mpr⟩,
    m.trans l.symm,(not_congr m).trans u.symm,?_⟩
  change LocalAndChain J.width false (meaningOf listBool (a (f i)))
  rw [y]
  exact target_measures width c

open Branching

theorem tree_pair_measures (width : 3 ≤ J.width) (P : ℕ → Prop) (hp : REPred P) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i,
      ∃ (a : Directional (larger J)) (b : Directional (larger (up J))),
        treeNum a = (f i).1 ∧ treeNum b = (f i).2 ∧
        a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ denotes a = denotes b ∧
        LocalAndChain J.width false (denotes a) ∧ ¬ Definable (up J) false (denotes a) ∧
        (P i ↔ TreeLeast J.width false (denotes a)) ∧
        (¬ P i ↔ TreeLeast (J.width+1) false (denotes a)) := by
  obtain ⟨g,c,t⟩ := width_measures width P hp
  obtain ⟨l,cl,L⟩ := tree_output (larger J)
  obtain ⟨r,cr,R⟩ := tree_output (larger (up J))
  refine ⟨_,(cl.comp (Computable.fst.comp c)).pair (cr.comp (Computable.snd.comp c)),fun i => ?_⟩
  obtain ⟨a,ea,na,sa⟩ := L _ (t i).1.1
  obtain ⟨b,eb,nb,sb⟩ := R _ (t i).1.2.1
  have no := (t i).1.2.2.2.1
  have yes := (t i).2.1.trans (two_widths (t i).1.1 no).1
  have u : denotes a = meaningOf listBool (g i).1 := funext fun x => propext (sa x)
  have v : denotes b = meaningOf listBool (g i).2 := funext fun x => propext (sb x)
  have high : Recognizes (larger J) (meaningOf listBool (g i).1) :=
    (ordinary_def _).mp ⟨a,(tree_number _ _).mp na,by simp,u⟩
  refine ⟨a,b,ea,eb,(tree_number _ _).mp na,(tree_number _ _).mp nb,?_⟩
  rw [u,v,ordinary_def]
  refine ⟨(t i).1.2.2.1,(t i).2.2.2,no,⟨fun m => least_at (yes.mp m) ((t i).2.1.mp m),?_⟩,
    ⟨fun m => least_at high ((t i).2.2.1.mp m),fun h m =>
      h.2 J (Nat.lt_succ_self _) ((ordinary_def _).mpr (yes.mp m))⟩⟩
  rintro ⟨⟨I,k,d⟩,_⟩
  have z := count_bound ((ordinary_def _).mp d)
  rw [k] at z
  exact yes.mpr ((either_band z).resolve_right no)


end SyntaxCode
end Index
