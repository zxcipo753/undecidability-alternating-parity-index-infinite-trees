module
public import Index.DirectionalFormulas
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

noncomputable abbrev treeNum (p : Mu J Unit Bool Empty) := number listBool (· ≤ ·) p
noncomputable abbrev treeOK (J : Band) := valid listBool (· ≤ ·) J
abbrev Pair (J : Band) := ℕ × {k : ℕ // treeOK J k = true}
def pairN (z : Pair J) := (z.1,z.2.val)

noncomputable def formula (z : Pair J) :=
  Classical.choose ((valid_spec _ _ _ _).mp z.2.property)

theorem decoded (z : Pair J) : treeNum (formula z) = z.2.val ∧ (formula z).ranked Empty.elim :=
  Classical.choose_spec ((valid_spec _ _ _ _).mp z.2.property)

noncomputable def treeLanguage (z : Pair J) (t : Tree Bool) :=
  meaning t (toTree (formula z)) Empty.elim []

noncomputable def treeTest (z : Pair J) : Presentation (treeLanguage z) :=
  let c := compileModal (toTree (formula z)) Empty.elim ((tree_number _ _).mpr (decoded z).2)
  ⟨J,c.State,c.listing,_,outputTable c,c.start,compiled_modal c⟩

theorem tree_observed (J : Band) :
    Effective.Observed listBool false (@pairN J) treeTest := by
  refine ⟨⟨fun z => (compute (action cost) z.2,J.lo,J.width), (cost_rec.comp .snd).pair
    (.const _),fun z => ?_⟩,fun z => directionalEval J.lo z.2,
    ((directional_rec _).comp (sndP .fst) .snd).to₂,fun z g => ?_⟩
  · simp only [sizeOfTest,treeTest,compile_size,pairN]
    rw [← (decoded z).1,treeNum,compute_exact,tree_size listBool _ Empty.elim]
  · change directionalEval J.lo z.2.val g = true ↔ _
    rw [← (decoded z).1]
    exact directional_spec _ _

theorem compare_tree (J : Band) :
    ∃ b : Duo → Bool, Primrec b ∧ ∀ i k, b (i,k) = true ↔
      ∃ p : Mu J Unit Bool Empty, treeNum p = k ∧ p.ranked Empty.elim ∧
        ∀ t, meaning t (toTree p) Empty.elim [] ↔ meaningOf listBool i t := by
  have obs : Effective.Observed listBool false (@pairN J) (fun z => decodeTable listBool z.1) :=
    observed_pull (observed_number listBool false (Primrec.id (α := ℕ))) Prod.fst
      ⟨_,.fst,fun _ => rfl⟩
  obtain ⟨f,r,e⟩ := same_rec (tree_observed J) obs
  refine ⟨fun z => treeOK J z.2 && f z,
    andP ((check_rec _ _ _ _).comp .snd) r,fun i k => ?_⟩
  rw [Bool.and_eq_true]
  have g (h : treeOK J k = true) :
      f (i,k) = true ↔ ∀ t, treeLanguage (J := J) (i,⟨k,h⟩) t ↔ meaningOf listBool i t := by
    exact (iff_of_eq (congrArg (· = true) (e (i,⟨k,h⟩)))).trans (same_language _ _ _)
  constructor
  · rintro ⟨h,w⟩
    let z : Pair J := (i,⟨k,h⟩)
    exact ⟨_,(decoded z).1,(decoded z).2,(g h).mp w⟩
  · rintro ⟨p,h,n,w⟩
    have v := (valid_spec listBool (· ≤ ·) J k).mpr ⟨p,h,n⟩
    refine ⟨v,(g v).mpr ?_⟩
    let z : Pair J := (i,⟨k,v⟩)
    have eq := unique listBool (· ≤ ·) (formula z) p ((decoded z).1.trans h.symm)
    rw [← eq] at w
    exact w

theorem tree_output (J : Band) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, AtBand J i →
      ∃ p : Mu J Unit Bool Empty, treeNum p = f i ∧ numbered Empty.elim (toTree p) ∧
        ∀ t, meaning t (toTree p) Empty.elim [] ↔ meaningOf listBool i t := by
  obtain ⟨b,r,e⟩ := compare_tree J
  let ok := fun i => validTable i && hasBand listBool J i
  have v : Primrec ok := andP validTable_rec (hasBand_rec _ _)
  have c : Primrec₂ (fun i k => !ok i || b (i,k)) :=
    (orP (notP (v.comp .fst)) r).to₂
  have ex : ∀ i, ∃ k, (!ok i || b (i,k)) = true := by
    intro i
    cases h : ok i with
    | false => exact ⟨0,rfl⟩
    | true =>
      obtain ⟨n,w⟩ := read_modal i ((at_band _ _).mp h)
      let p := ofTree (readModal i ((at_band _ _).mp h))
      refine ⟨treeNum p,(e _ _).mpr ⟨p,rfl,(tree_number _ _).mp ?_,?_⟩⟩
      · rw [show toTree p = _ from roundtrip _]
        exact n
      · rw [show toTree p = _ from roundtrip _]
        exact w
  obtain ⟨f,u,y⟩ := choose_number c ex
  refine ⟨f,u,fun i h => ?_⟩
  have t := y i
  rw [show ok i = true from (at_band _ _).mpr h] at t
  obtain ⟨p,s,n,w⟩ := (e i _).mp t
  exact ⟨p,s,(tree_number _ _).mpr n,w⟩

end SyntaxCode
end Index
