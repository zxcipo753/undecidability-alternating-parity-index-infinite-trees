module
public import Index.AllFrames
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform SerialProof
open scoped Classical
set_option maxHeartbeats 2000000
variable {J K : Band} {A : Type}

theorem expand_alphabet (a : A) (R : A → A → Prop) (binary fin : Bool)
    (p : Mu K Unit Unit Empty) :
    Expressible R binary fin J false (mapAtoms (fun _ => ()) p) ↔
      Expressible Eq binary fin J false p := by
  constructor
  · rintro ⟨q,r,_,v⟩
    refine ⟨mapAtoms (fun _ => a) q,(map_rank _ _ _).mpr r,by simp,?_⟩
    intro X M m x
    rw [map_interp]
    have h := v X (mapFrame (fun _ => a) M) m x
    rw [map_interp] at h
    have e : mapFrame (fun _ => ()) (mapFrame (fun _ => a) M) = M := by
      cases M
      rfl
    rwa [e] at h
  · rintro ⟨q,r,_,v⟩
    refine ⟨mapAtoms (fun _ => ()) q,(map_rank _ _ _).mpr r,by simp,?_⟩
    intro X M m x
    rw [map_interp,map_interp]
    exact v X _ m x

theorem modal_index_listed (width : 3 ≤ J.width) (al : Listing A) (a : A)
    (R : A → A → Prop) (binary fin : Bool) :
    Complete (GeneralIndex al R binary fin J) := by
  let erase := fun _ : A => ()
  let r := compute (action (substitution listUnit al erase))
  have cr : Computable r := (substitute_rec _ _ _).to_comp
  have eq (p : Mu (larger J) Unit Unit Empty) :
      r (number listUnit Eq p) = number al R (mapAtoms erase p) :=
    (fold_correct listUnit Eq _ p Empty.elim _ (Nat.lt_succ_self _)).trans
      (substitute_exact listUnit al erase R p Empty.elim)
  have out : ∀ P : ℕ → Prop, REPred P → ∃ f : ℕ → ℕ, Computable f ∧ ∀ i,
      ∃ p : Mu (larger J) Unit Unit Empty, number listUnit Eq p = f i ∧ p.ranked Empty.elim ∧
      (P i ↔ Expressible Eq binary fin J false p) := by
    intro P hp
    cases binary
    · obtain ⟨f,c,t⟩ := frame_outputs width P hp
      refine ⟨_,Computable.fst.comp (Computable.snd.comp c),fun i => ?_⟩
      obtain ⟨_,p,_,_,u,_,_,n,_,z⟩ := t i
      refine ⟨p,u,n,?_⟩
      simpa [Expressible,admitsBlank] using (z fin).2.2.2.2.1
    · obtain ⟨f,c,t⟩ := pair_output width P hp
      refine ⟨_,Computable.fst.comp c,fun i => ?_⟩
      obtain ⟨p,_,u,_,n,_,z⟩ := t i
      refine ⟨p,u,n,?_⟩
      simpa [Expressible,HasRank] using (z fin).2.1
  have hard : ∀ P : ℕ → Prop, REPred P → P ≤₀ GeneralIndex al R binary fin J := by
    intro P hp
    obtain ⟨f,c,t⟩ := out P hp
    have k : Primrec (fun z : ℕ => Effective.Uniform.code (coordinates (larger J),z)) := by routine
    refine ⟨_,k.to_comp.comp (cr.comp c),fun i => ?_⟩
    obtain ⟨p,u,n,z⟩ := t i
    have e : coded al R (mapAtoms erase p) =
        Effective.Uniform.code (coordinates (larger J),r (f i)) := by rw [coded,← u,eq]
    rw [← e,general_membership _ _ _ _ _ _ ((map_rank _ _ _).mpr n)]
    exact z.trans (expand_alphabet a R binary fin p).symm
  exact ⟨general_re al a R _ _ _,hard,hard_undecidable hard⟩

end SyntaxCode
end Index
