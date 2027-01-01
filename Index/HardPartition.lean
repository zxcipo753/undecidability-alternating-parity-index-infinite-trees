module
public import Index.StartCodes
@[expose] public section
namespace Index
namespace Effective
open Compile
variable {J : Band} {Q G : Type}

def Good (J : Band) (n : ℕ) :=
  ∃ d, readNumber (boards J) n = some d ∧ d.band = larger J

theorem good_of_band (J : Band) (n : ℕ) :
    hasBand (boards J) (larger J) n = true ↔ Good J n := by
  unfold hasBand Good
  rw [parse_ok]
  cases readNumber (boards J) n with
  | none =>
    have w : 2 ≠ J.width+1 := by have := J.both; omega
    simp [fits,emptyData,larger,w]
  | some d =>
    rcases d with ⟨⟨_,_,_⟩,_,_,_⟩
    simp [fits,trialData,larger]
    exact and_congr decide_eq_true_iff decide_eq_true_iff

theorem normalize_good (J : Band) (n : ℕ) : Good J (normalize (boards J) (larger J) n) :=
  (good_of_band _ _).mp ((hasBand_iff _ (pad J) _ _).mpr (normalize_ok _ (pad J) _ _))

theorem good_exact (n : ℕ) (h : Good J n) : boardLang J n = meaningOf (boards J) n := by
  change meaningOf (boards J) (normalize (boards J) (larger J) n) = _
  rw [normalize,(good_of_band _ _).mpr h,Bool.cond_true]

def AllGood (J : Band) (p : Trio) := Good J p.1 ∧ Good J p.2.1 ∧ Good J p.2.2

def ValidPartition (J : Band) (p : Trio) :=
  let D := meaningOf (boards J) p.1
  let S := meaningOf (boards J) p.2.1
  let T := meaningOf (boards J) p.2.2
  AllGood J p ∧ (∀ t, S t ∨ T t → D t) ∧ (∀ t, S t → ¬ T t) ∧
    (∃ L, Recognizes J L ∧ Separates S T L) ∧ (∃ L, Recognizes J L ∧ Separates T S L)

theorem numbered {L : Board J → Prop} (x : FixedTable (larger J) L) :
    ∃ d, Good J d ∧ boardLang J d = L :=
  ⟨_,⟨_,read_number (boards J) (forgetBand x),rfl⟩,fixed_number (boards J) x⟩

theorem adjust {L : ℕ → Board J → Prop}
    (h : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, boardLang J (f n) = L n) :
    ∃ g : ℕ → ℕ, Computable g ∧ ∀ n, Good J (g n) ∧ boardLang J (g n) = L n := by
  obtain ⟨f,c,e⟩ := h
  refine ⟨_,(normalize_rec (boards J) (larger J)).to_comp.comp c,fun n => ?_⟩
  have bnd := normalize_good J (f n)
  refine ⟨bnd,?_⟩
  rw [good_exact _ bnd]
  exact e n

theorem machine_codes [Listable Q] [Listable G] [Inhabited G]
    (J : Band) (M : MachineRule Q (Sheet G)) (a b c : G) :
    ∃ f : ℕ → Trio, Computable f ∧ ∀ n,
      AllGood J (f n) ∧ boardLang J (f n).1 = Compile.Domain J M ∧
      boardLang J (f n).2.1 = SeedPos J (loaded M (a :: b :: List.replicate n c)) (n+2) ∧
      boardLang J (f n).2.2 = Compile.Negatives J M := by
  obtain ⟨s,h,e⟩ := adjust (J := J) (seed_code J M a b c)
  obtain ⟨d,gd,ed⟩ := numbered (domainCode J M)
  obtain ⟨t,gt,et⟩ := numbered (errorCode J M)
  exact ⟨fun n => (d,s n,t),(Computable.const d).pair (h.pair (.const t)),
    fun n => ⟨⟨gd,(e n).1,gt⟩,ed,(e n).2,et⟩⟩

theorem partition_hard (J : Band) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Trio, Computable f ∧ ∀ n,
      ValidPartition J (f n) ∧ (p n ↔ PartitionProblem (boards J) J (f n)) := by
  classical
  obtain ⟨Y,R,i,j,k,M,a,b,c,w⟩ := loaded_source _ hp
  let _ : Listable Y := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  let _ : Listable R := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  obtain ⟨f,h,u⟩ := machine_codes J M a b c
  refine ⟨f,h,fun n => ?_⟩
  obtain ⟨v,d,s,t⟩ := u n
  simp only [ValidPartition,PartitionProblem,← good_exact _ v.1,← good_exact _ v.2.1,
    ← good_exact _ v.2.2,d,s,t]
  exact ⟨⟨v,seed_valid J M _ _⟩,(w n).symm.trans (seed_partition J M _ _ rfl).symm⟩

end Effective
end Index
