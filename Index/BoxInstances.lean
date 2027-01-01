module
public import Index.ThreeTransfers
public import Index.HardCover
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Effective Compile
set_option maxHeartbeats 1500000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

theorem some_resolution (m : FullEdges e) (x : X) : ∃ t, Resolution e x t := by
  choose f h using m
  exact ⟨sprout x (fun _ => f),rfl,fun _ _ => h _ _⟩

-- Only this direction is valid without a linearity hypothesis.
theorem box_resolution {l : X → A} {x : X} {B : Test J A Q} {q : Q}
    (h : Win (choiceGame false e l B) true (x,q)) (t : Tree X) (r : Resolution e x t) :
    Accept B q (l ∘ t) := by
  by_contra n
  exact excludes (choice_lift r ((negative_exact B q _).mpr n)) (choice_dual h)

theorem box_root (e : Edges X) (l : X → A) (x : X) (B : Test J A Q) (F : Positive Q) :
    Win (choiceGame false e l (rootTest B F)) true (x,none) ↔
      F.fn (fun q => Win (choiceGame false e l B) true (x,q)) := by
  have eq (q) := embed (choice_bound false e l B) (H := choiceGame false e l (rootTest B F))
    (fun z => (z.1,some z.2)) (by rintro ⟨u,s⟩ ⟨v,r⟩; simp)
    (fun _ _ => Iff.rfl) (x,q)
  rw [one_step (choice_bound _ _ _ _)]
  simp only [choiceGame,rootTest]
  apply iff_of_eq
  apply congrArg F.fn
  funext q
  apply propext
  change _ ↔ Win (choiceGame false e l B) true (x,q)
  rw [← eq]
  exact (one_step (choice_bound false e l (rootTest B F)) (x,some q)).symm

theorem box_meet (e : Edges X) (l : X → A) (x : X) (B : Test J A Q) (C : Test K A Z)
    (q : Q) (s : Z) :
    Win (choiceGame false e l (rootTest (meetTest B C) (meetRoot q s))) true (x,none) ↔
      Win (choiceGame false e l B) true (x,q) ∧ Win (choiceGame false e l C) true (x,s) := by
  rw [box_root]
  let H := choiceGame false e l (meetTest B C)
  change (Win H true (x,.inl q) ∧ Win H true (x,.inr s)) ↔ _
  apply and_congr
  · exact embed (choice_bound false e l B) (H := H) (fun v => (v.1,.inl v.2))
      (by rintro ⟨u,r⟩ ⟨v,s⟩; simp)
      (by intro v P; simp [H,choiceGame,meetTest,color,toLeft,unionBand,realize]) (x,q)
  · exact embed (choice_bound false e l C) (H := H) (fun v => (v.1,.inr v.2))
      (by rintro ⟨u,r⟩ ⟨v,s⟩; simp)
      (by intro v P; simp [H,choiceGame,meetTest,color,toRight,unionBand,realize]) (x,s)

variable {p : Trio}

def guardedSign (h : ValidCover J p) (i : Bool) :=
  conjoin (forgetBand (givenU h)) (givenV J p i)

theorem guarded_tree (h : ValidCover J p) (i : Bool) (t : Board J) :
    Accept (guardedSign h i).test (guardedSign h i).start t ↔
      meaningOf (boards J) (Effective.sides p.2 i) t :=
  ((guardedSign h i).spec t).trans (and_iff_right_of_imp (h.2.2 i t))

theorem guarded_subset (h : ValidCover J p) (e : Edges X) (l : X → Letter J) (x : X) (i : Bool) :
    Win (choiceGame false e l (guardedSign h i).test) true (x,(guardedSign h i).start) ↔
      Win (choiceGame false e l (givenU h).test) true (x,(givenU h).start) ∧
        Win (choiceGame false e l (givenV J p i).test) true (x,(givenV J p i).start) :=
  box_meet e l x (givenU h).test (givenV J p i).test _ _

theorem guarded_apart (h : ValidCover J p) :
    Apart (fun i => (guardedSign h i).test) (fun i => (guardedSign h i).start)
      (fun _ _ => false) := by
  intro X e m x l a b
  obtain ⟨t,r⟩ := some_resolution m x
  have f (i : Bool) :
      Win (mixed e l (guardedSign h i).test (fun _ => false)) true (x,(guardedSign h i).start) →
        meaningOf (boards J) (Effective.sides p.2 i) (l ∘ t) :=
    fun y => (guarded_tree h i _).mp (box_resolution (B := (guardedSign h i).test) y t r)
  exact given_dis h _ (f _ a) (f _ b)

theorem guarded_recovery (h : ValidCover J p) :
    Feasible J (Accept (givenU h).test (givenU h).start)
      (fun i => Accept (guardedSign h i).test (guardedSign h i).start) ↔
      CoverProblem (boards J) J p := by
  rw [show Accept (givenU h).test (givenU h).start = _ from
    funext fun t => propext ((givenU h).spec t),
    funext (fun i => funext fun t => propext (guarded_tree h i t))]
  rfl

end SerialProof
end Index
