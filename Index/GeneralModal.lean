module
public import Index.VariableBands
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 300000
variable {J K : Band} {A V X I : Type}

variable (al : Listing A) (a : A) (R : A → A → Prop)

noncomputable def generalStep (binary : Bool) (K : Band) (z : Input) (i : ℕ) :=
  valid al R (interval z.1) z.2 && valid al R K i &&
    equivalentN al a binary K (interval z.1) i z.2

theorem general_step_rec (binary : Bool) (K : Band) :
    Primrec₂ (generalStep al a R binary K) := by
  have r := (joint_equivalence al a binary).comp
    (((Primrec.const (coordinates K)).pair (Primrec.snd (α := Input) (β := ℕ))).pair .fst)
  dsimp only at r
  rw [reconstruct] at r
  exact (andP (andP ((joint_check al R).comp .fst) ((check_rec al R K false).comp .snd)) r).to₂

theorem general_spec (binary fin : Bool) (K : Band) (z : Input) :
    (∃ i, generalStep al a R binary K z i = true) ↔
      Problem al R binary fin (interval z.1) K false z.2 := by
  simp only [generalStep,Bool.and_eq_true,valid_spec]
  constructor
  · rintro ⟨i,⟨⟨p,h,np⟩,q,rfl,nq⟩,e⟩
    rw [← h] at e
    exact ⟨p,h,np,q,nq,by simp,(equivalent_spec al a R binary fin nq np).mp e⟩
  · rintro ⟨p,h,np,q,nq,_,e⟩
    refine ⟨_,⟨⟨p,h,np⟩,q,rfl,nq⟩,?_⟩
    rw [← h]
    exact (equivalent_spec al a R binary fin nq np).mpr e

theorem general_iff (binary fin : Bool) (K : Band) (k : ℕ) :
    GeneralIndex al R binary fin K k ↔
      ∃ z : Input, Effective.Uniform.code z = k ∧ Problem al R binary fin (interval z.1) K false z.2 := by
  constructor
  · rintro ⟨J,p,rfl,h,v⟩
    refine ⟨(coordinates J,number al R p),rfl,?_⟩
    dsimp only
    rw [reconstruct]
    exact ⟨p,rfl,h,v⟩
  · rintro ⟨⟨⟨l,w⟩,k⟩,rfl,p,h,n,v⟩
    refine ⟨_,p,?_,n,v⟩
    change number al R p = k at h
    simp only [coded,coordinates,interval,Nat.add_sub_cancel]
    exact congrArg (fun x : ℕ => Effective.Uniform.code ((l,w),x)) h

include a in
theorem general_re (binary fin : Bool) (K : Band) : REPred (GeneralIndex al R binary fin K) := by
  apply search_re (f := fun k i => decide (Effective.Uniform.code (unpackN (T := Input) k) = k) &&
    generalStep al a R binary K (unpackN k) i)
    (andP (eqP (codeP (unpackP .fst)) .fst)
      ((general_step_rec al a R binary K).comp (unpackP .fst) .snd)).to₂
  intro k
  rw [general_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,h,t⟩
    exact ⟨_,h,(general_spec al a R binary fin K _).mp ⟨i,t⟩⟩
  · rintro ⟨z,rfl,h⟩
    obtain ⟨i,t⟩ := (general_spec al a R binary fin K z).mpr h
    exact ⟨i,by simp [t]⟩

theorem bounded_modal_index (width : 3 ≤ J.width) (fin : Bool) :
    Complete (GeneralIndex listUnit Eq true fin J) := by
  have hard : ∀ p : ℕ → Prop, REPred p → p ≤₀ GeneralIndex listUnit Eq true fin J := by
    intro p hp
    obtain ⟨f,c,t⟩ := pair_output width p hp
    have r : Primrec (fun z : Duo => Effective.Uniform.code (coordinates (larger J),z.1)) := by routine
    refine ⟨_,r.to_comp.comp c,fun i => ?_⟩
    obtain ⟨x,y,u,_,n,_,z⟩ := t i
    have e : coded listUnit Eq x = Effective.Uniform.code (coordinates (larger J),(f i).1) := by rw [coded,u]
    rw [← e,general_membership _ _ _ _ _ x n]
    simpa [Expressible,HasRank] using (z fin).2.1
  exact ⟨general_re listUnit () Eq _ _ _,hard,hard_undecidable hard⟩

end SyntaxCode
end Index
