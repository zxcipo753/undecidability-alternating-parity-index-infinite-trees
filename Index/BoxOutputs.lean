module
public import Index.BoxInstances
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open SyntaxCode Effective
set_option maxHeartbeats 1500000
variable {J : Band} {p : Trio}

def NeedsCover (h : ValidCover J p) :=
  HasSerialCover (givenU h).test (givenU h).start (fun _ => false)
    (fun i => (guardedSign h i).test) (fun i => (guardedSign h i).start) (fun _ _ => false)

def Describes (h : ValidCover J p) (t : Probe J (Letter (up J))) :=
  let _ : ∀ i, Fintype (guardedSign h i).State := fun i => enumerated (guardedSign h i).states
  Presents (givenU h).test (givenU h).start (fun _ => false)
    (fun i => (guardedSign h i).test) (fun i => (guardedSign h i).start) t

theorem box_description (width : 3 ≤ J.width) (h : ValidCover J p) :
    ∃ t, Describes h t := by
  let _ := enumerated (givenU h).states
  let _ : ∀ i, Fintype (guardedSign h i).State := fun i => enumerated (guardedSign h i).states
  exact presentation_exists (givenU h).test (givenU h).start (fun _ => false)
    (fun i => (guardedSign h i).test) (fun i => (guardedSign h i).start) (fun _ _ => false)
    width (guarded_apart h)

theorem tree_inclusion (h : ValidCover J p) (i) (s) :
    Accept (guardedSign h i).test (guardedSign h i).start s →
      Accept (givenU h).test (givenU h).start s :=
  fun r => ((givenU h).spec s).mpr (h.2.2 i s ((guarded_tree h i s).mp r))

-- The first function takes an input number to a triple of tree tables.
-- The second takes the code of any presentation of the indicated game.
-- There is no effective selection of t asserted between the two maps.
theorem hard_box_outputs (width : 3 ≤ J.width) (E : Alphabet (Letter J))
    (bl : Listing (Bare J)) (cl : Listing (Letter (up J) × Bool))
    (P : ℕ → Prop) (re : REPred P) :
    ∃ g : ℕ → Trio, Computable g ∧ ∃ f : ℕ → ℕ × ℕ × ℕ, Primrec f ∧
      ∀ n, ∃ h : ValidCover J (g n),
        (P n ↔ CoverProblem (boards J) J (g n)) ∧ (∃ t, Describes h t) ∧
        ∀ t, Describes h t →
        let z := f (relNum cl Empty.elim t)
        ∃ (a : Mu J Unit Bool Empty) (l : Mu (larger J) Unit Unit Empty)
            (d : Mu (larger (up J)) Unit Unit Empty),
          number listBool (· ≤ ·) a = z.1 ∧ number listUnit Eq l = z.2.1 ∧
          number listUnit Eq d = z.2.2 ∧ a.ranked Empty.elim ∧ l.ranked Empty.elim ∧
          d.ranked Empty.elim ∧ ∀ fin,
            FrameIncreasing false fin a ∧ FrameEquivalent false fin l d ∧ ¬ admitsBlank (up J) fin l ∧
            (NeedsCover h → posAt fin a ∧ admitsBlank J fin l ∧ minimumBlank J.width fin l) ∧
            (posAt fin a ∨ admitsBlank J fin l → P n) ∧
            (¬ P n → ¬ posAt fin a ∧ ¬ admitsBlank J fin l ∧ minimumBlank (J.width+1) fin l) := by
  obtain ⟨g,cg,sg⟩ := cover_hard width P re
  obtain ⟨f,cf,sf⟩ := three_outputs width E bl cl
  refine ⟨g,cg,f,cf,fun n => ?_⟩
  obtain ⟨h,eh⟩ := sg n
  refine ⟨h,eh,box_description width h,fun t v => ?_⟩
  let _ := enumerated (givenU h).states
  let _ : ∀ i, Fintype (guardedSign h i).State := fun i => enumerated (guardedSign h i).states
  obtain ⟨a,l,d,pa,pl,pd,ra,rl,rd,m⟩ := sf (givenU h).test (givenU h).start (fun _ => false)
    (fun i => (guardedSign h i).test) (fun i => (guardedSign h i).start) (fun _ _ => false)
    (guarded_apart h) (tree_inclusion h) t v
  refine ⟨a,l,d,pa,pl,pd,ra,rl,rd,fun fin => ?_⟩
  obtain ⟨inc,eq,ex,small,back,large⟩ := m fin
  have r := (guarded_recovery h).trans eh.symm
  have b := fun y => r.mp (back y)
  exact ⟨inc,eq,ex,small,b,fun no =>
    ⟨fun z => no (b (.inl z)),fun z => no (b (.inr z)),large (fun y => no (r.mp y))⟩⟩

end SerialProof
end Index
