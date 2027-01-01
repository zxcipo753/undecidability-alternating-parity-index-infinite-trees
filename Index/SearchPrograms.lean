module
public import Index.TrialPrograms
public import Index.DecodePrograms
public import Index.PositiveInputs
@[expose] public section
namespace Index
namespace Effective
open Compile

abbrev Duo := ℕ × ℕ
abbrev Trio := ℕ × ℕ × ℕ
def sides (p : Duo) (b : Bool) := if b then p.2 else p.1

variable {A X : Type} [Primcodable X]

theorem observed_number (al : Listing A) (a : A) {f : X → ℕ} (h : Primrec f) :
    Observed al a id (fun z => decodeTable al (f z)) :=
  from_data equal_rec ⟨_,(table_rec _).comp h,fun _ => rfl⟩ (fun _ => table_reflects al a _)

theorem direct {Y : Type} [Primcodable Y] {f : X → Y} (h : Primrec f) : Known id f :=
  ⟨f,h,fun _ => rfl⟩

theorem partitionStage_primrec (al : Listing A) [Nonempty A] (J : Band) :
    Primrec₂ (fun (p : Trio) (q : Duo) =>
      partitionStage al J p.1 p.2.1 p.2.2 q.1 q.2) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  unfold Primrec₂ partitionStage
  apply known_rec
  apply partition_rec (a := a)
  · apply observed_number; program
  · apply observed_number; program
  · apply observed_number; program
  · apply direct; program
  · apply direct; program

theorem separateStage_primrec (al : Listing A) [Nonempty A] (J : Band) :
    Primrec₂ (fun p : Duo => separateStage al J p.1 p.2) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  unfold Primrec₂ separateStage
  apply known_rec
  apply separate_rec (a := a)
  · apply observed_number; program
  · apply observed_number; program
  · exact direct .snd

theorem coverStage_primrec (al : Listing A) [Nonempty A] (J : Band) :
    Primrec₂ (fun (p : Trio) (q : Duo) => coverStage al J p.1 (sides p.2) q.1 q.2) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  unfold Primrec₂ coverStage
  apply known_rec
  apply cover_rec (a := a)
  · apply observed_number; program
  · intro b
    apply observed_number
    cases b <;> simp only [sides,ite_true,Bool.false_eq_true,ite_false] <;> program
  · apply direct; program
  · apply direct; program

theorem positiveStage_primrec (J : Band) : Primrec₂ (positiveStage J) := by
  unfold Primrec₂ positiveStage
  exact known_rec (positive_rec (observed_number _ _ .fst) J (direct .snd))

theorem alternating_primrec (al : Listing A) [Nonempty A] (J : Band) :
    Primrec₂ (fun n => indexSearch al J (decodeTable al n)) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact known_rec (index_rec (observed_number al a .fst) J (direct .snd))

theorem search_re {f : X → ℕ → Bool} (h : Primrec₂ f) {P : X → Prop}
    (e : ∀ x, (∃ k, f x k = true) ↔ P x) : REPred P := by
  have u : Partrec (fun x => Nat.rfind (fun k => Part.some (f x k))) :=
    Partrec.rfind h.to_comp.partrec.to₂
  apply u.dom_re.of_eq
  intro x
  exact (Nat.rfind_dom (p := fun k => Part.some (f x k))).trans (by simp [e])

theorem two_search_re {f : X → Duo → Bool} (h : Primrec₂ f) {P : X → Prop}
    (e : ∀ x, (∃ i j, f x (i,j) = true) ↔ P x) : REPred P := by
  apply search_re (f := fun x n => f x (Nat.unpair n))
    (h.comp .fst (Primrec.unpair.comp .snd)).to₂
  intro x
  rw [← e]
  exact ⟨fun ⟨_,v⟩ => ⟨_,_,v⟩,fun ⟨i,j,v⟩ => ⟨Nat.pair i j,by simpa using v⟩⟩

def PartitionProblem (al : Listing A) (J : Band) (p : Trio) :=
  Partition J (meaningOf al p.1) (meaningOf al p.2.1) (meaningOf al p.2.2)

def SeparationProblem (al : Listing A) (J : Band) (p : Duo) :=
  ∃ L, Recognizes J L ∧ Separates (meaningOf al p.1) (meaningOf al p.2) L

def CoverProblem (al : Listing A) (J : Band) (p : Trio) :=
  Feasible J (meaningOf al p.1) (fun b => meaningOf al (sides p.2 b))

theorem partition_re (al : Listing A) [Nonempty A] (J : Band) :
    REPred (PartitionProblem al J) :=
  two_search_re (partitionStage_primrec al J) fun p => partition_stage al J p.1 p.2.1 p.2.2

theorem separation_re (al : Listing A) [Nonempty A] (J : Band) :
    REPred (SeparationProblem al J) :=
  search_re (separateStage_primrec al J) fun p => separate_stage al J p.1 p.2

theorem cover_re (al : Listing A) [Nonempty A] (J : Band) :
    REPred (CoverProblem al J) :=
  two_search_re (coverStage_primrec al J) fun p => cover_stage al J p.1 (sides p.2)

theorem positive_re (J : Band) :
    REPred (fun n => PositiveLetter J (meaningOf listBool n)) :=
  search_re (positiveStage_primrec J) (positive_stage J)

theorem alternating_re (al : Listing A) [Nonempty A] (J : Band) :
    REPred (fun n => Recognizes J (meaningOf al n)) :=
  search_re (alternating_primrec al J) fun n => index_search al J (decodeTable al n)

end Effective
end Index
