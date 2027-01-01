module
public import Index.TableNumbers
public import Index.BinaryTables
@[expose] public section
namespace Index
namespace Compile
variable {A Q Y : Type} {J : Band}

-- Invalid numerical tables denote the empty language. Every output
-- below decodes successfully by read_number.
def decodeTable (al : Listing A) (n : ℕ) : Presentation (meaningOf al n) :=
  match e : readNumber al n with
  | none => forgetBand (fixedChange (rootCheck ⟨0,2,le_rfl⟩ (fun _ : A => False))
      (by simp [meaningOf,e]))
  | some d =>
    let x := asPresentation al d
    ⟨_,_,x.states,x.test,x.table,x.start,fun t =>
      (x.spec t).trans (by simp [meaningOf,e])⟩

def partitionStage (al : Listing A) (J : Band) (d s t i j : ℕ) :=
  partitionSearch al J (decodeTable al d) (decodeTable al s) (decodeTable al t) i j

def separateStage (al : Listing A) (J : Band) (p n i : ℕ) :=
  separateSearch al J (decodeTable al p) (decodeTable al n) i

def coverStage (al : Listing A) (J : Band) (d : ℕ) (v : Bool → ℕ) (i j : ℕ) :=
  coverSearch al J (decodeTable al d) (fun b => decodeTable al (v b)) i j

theorem partition_stage (al : Listing A) (J : Band) (d s t : ℕ) :
    (∃ i j, partitionStage al J d s t i j = true) ↔
      Partition J (meaningOf al d) (meaningOf al s) (meaningOf al t) :=
  partition_search _ _ _ _ _

theorem separate_stage (al : Listing A) (J : Band) (p n : ℕ) :
    (∃ i, separateStage al J p n i = true) ↔
      ∃ L, Recognizes J L ∧ Separates (meaningOf al p) (meaningOf al n) L :=
  separation_search _ _ _ _

theorem cover_stage (al : Listing A) (J : Band) (d : ℕ) (v : Bool → ℕ) :
    (∃ i j, coverStage al J d v i j = true) ↔
      Feasible J (meaningOf al d) (fun b => meaningOf al (v b)) :=
  cover_search _ _ _ _

variable [Listable Q] [Listable Y]

theorem numeric_partition (J : Band) (M : MachineRule Q Y) :
    let al := listing (Letter J)
    let d := number al (forgetBand (domainCode J M))
    let s := number al (forgetBand (startCode J M))
    let t := number al (forgetBand (errorCode J M))
    let D := meaningOf al d
    let S := meaningOf al s
    let T := meaningOf al t
    (∀ x, S x ∨ T x → D x) ∧ (∀ x, S x → ¬ T x) ∧
      (∃ L, Recognizes J L ∧ Separates S T L) ∧ (∃ L, Recognizes J L ∧ Separates T S L) ∧
      ((∃ i j, partitionStage al J d s t i j = true) ↔ Halts M) := by
  dsimp only
  simp only [partition_stage,meaning_number,partition_iff,and_true]
  exact valid_promise J M

theorem numeric_signed (width : 3 ≤ J.width) (M : MachineRule Q Y) :
    let al := listing (Letter J)
    let d := number al (forgetBand (coverCode width M))
    let v := fun b => number al (signedCode J M b)
    let V := fun b => meaningOf al (v b)
    (∃ a, readNumber al d = some a ∧ a.band = J) ∧
      (∀ b x, V b x → meaningOf al d x) ∧ (∀ x, V false x → ¬ V true x) ∧
      ((∃ i, separateStage al J (v true) (v false) i = true) ↔ Halts M) ∧
      ((∃ i j, coverStage al J d v i j = true) ↔ Halts M) := by
  dsimp only
  refine ⟨⟨_,read_number _ _,rfl⟩,?_⟩
  simp only [separate_stage,cover_stage,meaning_number]
  exact ⟨forced_sub J M,forced_disjoint J M,separation_iff width M,prescribed_iff width M⟩

def twoNumbers (width : 3 ≤ J.width) (M : MachineRule Q Y) : ℕ × ℕ :=
  (number listBool (forgetBand (alternating width (firstSpan J) M)),
   number listBool (forgetBand (alternating width (secondSpan J) M)))

theorem numeric_minima (width : 3 ≤ J.width) (M : MachineRule Q Y) :
    let w := twoNumbers width M
    let L := meaningOf listBool w.1
    (∃ a, readNumber listBool w.1 = some a ∧ a.band = larger J) ∧
    (∃ b, readNumber listBool w.2 = some b ∧ b.band = larger (up J)) ∧
    L = meaningOf listBool w.2 ∧ L = inputLanguage (npta width M) ∧
    ¬ Recognizes (up J) L ∧ (Recognizes J L ↔ Halts M) ∧
    (Minimum L J.width ↔ Halts M) ∧ (Minimum L (J.width+1) ↔ ¬ Halts M) := by
  dsimp only [twoNumbers]
  refine ⟨⟨_,read_number _ _,rfl⟩,⟨_,read_number _ _,rfl⟩,?_⟩
  simp only [meaning_number]
  have eq : output J M = inputLanguage (npta width M) :=
    funext fun t => propext (npta_exact width M t).symm
  simp only [eq,true_and]
  exact (generated_minima width M).2.2

end Compile
end Index
