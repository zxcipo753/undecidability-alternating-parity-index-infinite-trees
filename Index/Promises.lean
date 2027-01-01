module
public import Index.Completeness
@[expose] public section
namespace Index
namespace Effective
open Compile
open scoped Classical
variable {J : Band} {X : Type} [Primcodable X]

def Proper (J : Band) (x : Trio) :=
  (∃ d s t, readNumber (boards J) x.1 = some d ∧ readNumber (boards J) x.2.1 = some s ∧
    readNumber (boards J) x.2.2 = some t) ∧
  (∀ t, meaningOf (boards J) x.2.1 t ∨ meaningOf (boards J) x.2.2 t → meaningOf (boards J) x.1 t) ∧
  ∀ t, meaningOf (boards J) x.2.1 t → ¬ meaningOf (boards J) x.2.2 t

theorem proper_of_valid {x : Trio} (h : ValidPartition J x) : Proper J x := by
  obtain ⟨⟨⟨_,d,_⟩,⟨_,s,_⟩,⟨_,t,_⟩⟩,a,b,_⟩ := h
  exact ⟨⟨_,_,_,d,s,t⟩,a,b⟩

theorem valid_code_rec (J : Band) :
    PrimrecPred (fun n => ∃ x, readNumber (boards J) n = some x) := by
  apply (Primrec.eq.comp validTable_rec (.const true)).of_eq
  intro n
  rw [validTable_eq (boards J),Option.isSome_iff_exists]

theorem proper_rec (J : Band) : PrimrecPred (Proper J) := by
  have d := observed_number (boards J) (pad J) (f := fun z : Trio => z.1) .fst
  have s := observed_number (boards J) (pad J) (f := fun z : Trio => z.2.1) (fstP .snd)
  have t := observed_number (boards J) (pad J) (f := fun z : Trio => z.2.2) (sndP .snd)
  have u := known_rec (included_rec (observed_or s t) d)
  have v := known_rec (included_rec s (observed_neg t))
  have k := valid_code_rec J
  apply (((k.comp .fst).and ((k.comp (fstP .snd)).and (k.comp (sndP .snd)))).and
    ((Primrec.eq.comp u (.const true)).and (Primrec.eq.comp v (.const true)))).of_eq
  intro z
  simp only [Proper,included_exact]
  exact and_congr ⟨fun ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩⟩ => ⟨_,_,_,a,b,c⟩,
    fun ⟨_,_,_,a,b,c⟩ => ⟨⟨_,a⟩,⟨_,b⟩,⟨_,c⟩⟩⟩ Iff.rfl

theorem pair_rec (J : Band) : PrimrecPred (ValidPair J) := by
  have s := observed_number (boards J) (pad J) (f := fun z : Duo => z.1) .fst
  have t := observed_number (boards J) (pad J) (f := fun z : Duo => z.2) .snd
  have v := known_rec (included_rec s (observed_neg t))
  have k := valid_code_rec J
  apply (((k.comp .fst).and (k.comp .snd)).and (Primrec.eq.comp v (.const true))).of_eq
  intro z
  simp only [ValidPair,included_exact]
  exact and_congr ⟨fun ⟨⟨_,a⟩,⟨_,b⟩⟩ => ⟨_,_,a,b⟩,fun ⟨_,_,a,b⟩ => ⟨⟨_,a⟩,⟨_,b⟩⟩⟩ Iff.rfl

theorem right_band (J : Band) (n : ℕ) :
    (∃ d, readNumber (boards J) n = some d) ∧ hasBand (boards J) J n = true ↔
    ∃ d, readNumber (boards J) n = some d ∧ d.band = J := by
  unfold hasBand
  rw [parse_ok]
  cases readNumber (boards J) n with
  | none => simp
  | some d =>
    rcases d with ⟨⟨_,_,_⟩,_,_,_⟩
    cases J
    simp [fits,trialData]
    exact and_congr decide_eq_true_iff decide_eq_true_iff

theorem valid_cover_rec (J : Band) : PrimrecPred (ValidCover J) := by
  have d := observed_number (boards J) (pad J) (f := fun z : Trio => z.1) .fst
  have s := observed_number (boards J) (pad J) (f := fun z : Trio => z.2.1) (fstP .snd)
  have t := observed_number (boards J) (pad J) (f := fun z : Trio => z.2.2) (sndP .snd)
  have u := known_rec (included_rec s d)
  have v := known_rec (included_rec t d)
  have k := (valid_code_rec J).and (Primrec.eq.comp (hasBand_rec (boards J) J) (.const true))
  apply ((k.comp .fst).and (((pair_rec J).comp ((sndP .snd).pair (fstP .snd))).and
    ((Primrec.eq.comp u (.const true)).and (Primrec.eq.comp v (.const true))))).of_eq
  intro z
  simp only [ValidCover,right_band,included_exact,Bool.forall_bool,sides,ite_true,
    Bool.false_eq_true,ite_false]

theorem restrict_search {R P : X → Prop} {b : X → ℕ → Bool} (h : PrimrecPred R)
    (k : Primrec₂ b) (e : ∀ x, (∃ n, b x n = true) ↔ P x) :
    REPred (fun x => R x ∧ P x) := by
  apply search_re (f := fun x n => decide (R x) && b x n)
    (Primrec.and.comp (h.decide.comp .fst) (k.comp .fst .snd)).to₂
  intro x
  simp only [Bool.and_eq_true,decide_eq_true_eq,exists_and_left,e]

theorem restrict_two {R P : X → Prop} {b : X → Duo → Bool} (h : PrimrecPred R)
    (k : Primrec₂ b) (e : ∀ x, (∃ i j, b x (i,j) = true) ↔ P x) :
    REPred (fun x => R x ∧ P x) := by
  apply two_search_re (f := fun x n => decide (R x) && b x n)
    (Primrec.and.comp (h.decide.comp .fst) (k.comp .fst .snd)).to₂
  intro x
  simp only [Bool.and_eq_true,decide_eq_true_eq,exists_and_left,e]

theorem promised_partition (J : Band) :
    let P := fun x => Proper J x ∧ PartitionProblem (boards J) J x
    REPred P ∧ ∀ p : ℕ → Prop, REPred p → p ≤₀ P := by
  let _ : Nonempty (Letter J) := ⟨pad J⟩
  refine ⟨restrict_two (proper_rec J) (partitionStage_primrec _ J)
    (fun x => partition_stage _ J x.1 x.2.1 x.2.2),fun p hp => ?_⟩
  obtain ⟨f,h,u⟩ := partition_hard J p hp
  exact ⟨f,h,fun n => (u n).2.trans (and_iff_right (proper_of_valid (u n).1)).symm⟩

theorem promised_separation (w : 3 ≤ J.width) :
    let P := fun x => ValidPair J x ∧ SeparationProblem (boards J) J x
    REPred P ∧ ∀ p : ℕ → Prop, REPred p → p ≤₀ P := by
  let _ : Nonempty (Letter J) := ⟨pad J⟩
  refine ⟨restrict_search (pair_rec J) (separateStage_primrec _ J)
    (fun x => separate_stage _ J x.1 x.2),fun p hp => ?_⟩
  obtain ⟨f,h,u⟩ := separation_hard w p hp
  exact ⟨f,h,fun n => (u n).2.trans (and_iff_right (u n).1).symm⟩

theorem promised_cover (w : 3 ≤ J.width) :
    let P := fun x => ValidCover J x ∧ CoverProblem (boards J) J x
    REPred P ∧ ∀ p : ℕ → Prop, REPred p → p ≤₀ P := by
  let _ : Nonempty (Letter J) := ⟨pad J⟩
  refine ⟨restrict_two (valid_cover_rec J) (coverStage_primrec _ J)
    (fun x => cover_stage _ J x.1 (sides x.2)),fun p hp => ?_⟩
  obtain ⟨f,h,u⟩ := cover_hard w p hp
  exact ⟨f,h,fun n => (u n).2.trans (and_iff_right (u n).1).symm⟩

end Effective
end Index
