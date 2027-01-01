module
public import Index.RawLeaves
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

def jointly (U : Test J A Q) (r : Q) (B : BranchTest J A Z) (q : Z) :
    BranchTest J A (Option (Q ⊕ Z)) where
  act z a P :=
    let u := fun t => U.delta t a (fun w => P false (w.1,some (.inl w.2.1),w.2.2))
    let v := fun t => B.act t a (fun b w => P b (w.1,some (.inr w.2.1),w.2.2))
    match z with
    | none => u r ∧ v q
    | some (.inl t) => u t
    | some (.inr t) => v t
  mono z a P R h := by
    rcases z with _|(_|_)
    · exact fun y => ⟨U.mono _ _ _ _ (fun _ => h _ _) y.1,B.mono _ _ _ _ (fun _ _ => h _ _) y.2⟩
    · exact U.mono _ _ _ _ (fun _ => h _ _)
    · exact B.mono _ _ _ _ (fun _ _ => h _ _)

theorem joint_win (U : Test J A Q) (r : Q) (B : BranchTest J A Z) (q : Z)
    (e : Edges X) (l : X → A) (x : X) :
    Win (branchGame e l (jointly U r B q)) true (x,none) ↔
      Win (choiceGame false e l U) true (x,r) ∧ Win (branchGame e l B) true (x,q) := by
  let G := branchGame e l (jointly U r B q)
  have u := embed (choice_bound false e l U) (H := G) (fun z => (z.1,some (.inl z.2)))
    (by rintro ⟨_,_⟩ ⟨_,_⟩; simp) (fun _ _ => Iff.rfl) (x,r)
  have v := embed (branch_bound e l B) (H := G) (fun z => (z.1,some (.inr z.2)))
    (by rintro ⟨_,_⟩ ⟨_,_⟩; simp) (fun _ _ => Iff.rfl) (x,q)
  rw [← u,← v,one_step (branch_bound _ _ _)]
  exact and_congr (one_step (branch_bound e l (jointly U r B q)) (x,some (.inl r))).symm
    (one_step (branch_bound e l (jointly U r B q)) (x,some (.inr q))).symm

open Effective
variable [Listable Q] [Listable A] [Fintype Q] [Fintype A]
    {p : Trio} {M : MachineRule Q A} {s : Config Q A} {k : ℕ}

theorem raw_cover (width : 3 ≤ J.width) (h : ValidCover J p)
    (d : MachineTables J M s k p) (zero : s.head = 0) (stop : Effective.Stops M s) :
    NeedsCover h := by
  obtain ⟨Z,f,L,inv⟩ := (loaded_iff M s zero k).mp stop
  obtain ⟨T,g,B,q,b,spec⟩ := raw_leaves J L inv
  have guides (a : Bool × Bool) : Nonempty (Guide J a.1 a.2) := guide_exists width _ _
  let C : Guides J := fun a => Classical.choice (guides a)
  let _ : ∀ a, Fintype (C a).State := fun a => (C a).fin
  let _ := enumerated (givenU h).states
  let R := judge B q b C
  let F := fun i => jointly (givenU h).test (givenU h).start R (.inl i)
  refine ⟨_,fun _ => inferInstanceAs (Fintype (Bool × Option ((givenU h).State ⊕ Seats T C))),
    fun i => splitModes (F i),fun _ => (false,none),fun _ a => a.2.1.1,?_⟩
  intro X e m x
  have resultAt (l : X → Letter J) (i : Bool) :
      Win (mixed e l (splitModes (F i)) (fun a => a.2.1.1)) true (x,false,none) ↔
        BaseAt h e l x ∧ answer B q b C e l x i :=
    (split_modes _ _ _ _ _).trans (joint_win _ _ _ _ _ _ _)
  constructor
  · intro l
    constructor
    · intro a
      have dom : Entire e l (Compile.enlargedLeaf J M) x := by
        intro t r
        have u := ((givenU h).spec _).mp (box_resolution a t r)
        rw [d.1] at u
        exact u
      obtain ⟨i,v,_⟩ := answer_correct B q b C m (spec X e m l).1 dom
      exact ⟨i,(resultAt l i).mpr ⟨a,v⟩⟩
    · rintro ⟨i,u⟩
      exact ((resultAt l i).mp u).1
  · intro i l a
    have baseAt := ((guarded_subset h e l x i).mp a).1
    have sign (t) (r : Resolution e x t) : RawSign J M s k i (l ∘ t) := by
      rw [← congrFun d.2 i]
      exact (guarded_tree h i _).mp (box_resolution (B := (guardedSign h i).test) a t r)
    have dom : Entire e l (Compile.Domain J M) x := by
      intro t r
      obtain ⟨w,_,z⟩ := sign t r
      exact ⟨w,z⟩
    obtain ⟨j,v,u,t,r,w,k',y⟩ := answer_correct B q b C m (spec X e m l).2 dom
    obtain ⟨w',s',g'⟩ := sign t r
    obtain rfl := decoded_term (k'.trans g'.symm)
    obtain rfl := s' j y
    exact ⟨(resultAt l j).mpr ⟨baseAt,v⟩,fun z =>
      (Bool.not_eq_self j).mp (u trivial _ ((resultAt l _).mp z).2)⟩

end SerialProof
end Index
