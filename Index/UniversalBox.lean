module
public import Index.ClockSigns
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open Effective
variable {L : Bool → Band} {S : Bool → Type}
abbrev Ledger (J : Band) (L : Bool → Band) (S : Bool → Type) := Tape (Annotated J) L S

def guaranteed (V : Bool → Board J → Prop) (e : Edges X) (x : X) (i : Bool)
    (l : X → Letter J) := ∀ t, Resolution e x t → V i (l ∘ t)

def boxAt (U : Test J (Letter J) Q) (r : Q) (e : Edges X) (x : X) (l : X → Letter J) :=
  Win (choiceGame false e l U) true (x,r)

def boxFamily (U : Test J (Letter J) Q) (r : Q) (V : Bool → Board J → Prop) :=
  ∃ (T : Bool → Type) (_ : ∀ i, Fintype (T i)) (Y : ∀ i, Test J (Letter J) (T i))
    (u : ∀ i, T i) (v : ∀ i, Mode J (T i)),
    ∀ (X : Type) (e : Edges X), FullEdges e → ∀ x, Covers (boxAt U r e x)
      (fun i l => boxAt U r e x l ∧ guaranteed V e x i l) (region Y u v e x)

variable [Listable Q] [Listable A] [Fintype Q] [Fintype A]
    {M : MachineRule Q A} {s : Config Q A} {k : ℕ}

theorem universal_box [Fintype I] (width : 3 ≤ J.width)
    (U : Test J (Letter J) I) (r : I) (exactU : ∀ t, Accept U r t ↔ Compile.prescribed J M t)
    (zero : s.head = 0) (stop : Effective.Stops M s) :
    boxFamily U r (RawSign J M s k) := by
  obtain ⟨Z,f,L,inv⟩ := (loaded_iff M s zero k).mp stop
  obtain ⟨T,g,B,q,b,spec⟩ := raw_leaves J L inv
  have guides (a : Bool × Bool) : Nonempty (Guide J a.1 a.2) := guide_exists width _ _
  let C : Guides J := fun a => Classical.choice (guides a)
  let _ : ∀ a, Fintype (C a).State := fun a => (C a).fin
  let R := judge B q b C
  let F := fun i => jointly U r R (.inl i)
  refine ⟨_,fun _ => inferInstanceAs (Fintype (Bool × Option (I ⊕ Seats T C))),
    fun i => splitModes (F i),fun _ => (false,none),fun _ a => a.2.1.1,?_⟩
  intro X e m x
  have resultAt (l : X → Letter J) (i : Bool) :
      Win (mixed e l (splitModes (F i)) (fun a => a.2.1.1)) true (x,false,none) ↔
        boxAt U r e x l ∧ answer B q b C e l x i :=
    (split_modes _ _ _ _ _).trans (joint_win _ _ _ _ _ _ _)
  constructor
  · intro l
    constructor
    · intro a
      have dom : Entire e l (Compile.enlargedLeaf J M) x := by
        intro t r
        have u := (exactU _).mp (box_resolution a t r)
        exact u
      obtain ⟨i,v,_⟩ := answer_correct B q b C m (spec X e m l).1 dom
      exact ⟨i,(resultAt l i).mpr ⟨a,v⟩⟩
    · rintro ⟨i,u⟩
      exact ((resultAt l i).mp u).1
  · intro i l a
    obtain ⟨baseAt,sign⟩ := a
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

