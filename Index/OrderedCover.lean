module
public import Index.OrderedLeaves
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
open Effective
def guaranteed (V : Bool → Page K W → Prop) (e : Edges X) (x : X) (i : Bool)
    (l : X → Ink K W) := ∀ t, Resolution e x t → V i (l ∘ t)

def boxAt (U : Test J (Ink K W) Q) (r : Q) (e : Edges X) (x : X) (l : X → Ink K W) :=
  Win (choiceGame false e l U) true (x,r)

def boxFamily (U : Test J (Ink K W) Q) (r : Q) (V : Bool → Page K W → Prop) :=
  ∃ (T : Bool → Type) (_ : ∀ i, Fintype (T i)) (Y : ∀ i, Test J (Ink K W) (T i))
    (u : ∀ i, T i) (v : ∀ i, SerialProof.Mode J (T i)),
    (∀ i, OrderedTest below (Y i)) ∧ ∀ (X : Type) (e : Edges X), FullEdges e → ∀ x, Covers (boxAt U r e x)
      (fun i l => boxAt U r e x l ∧ guaranteed V e x i l) (region Y u v e x)

variable [Fintype Q] [Fintype A]
    {M : MachineRule Q A} {s : Config Q A} {k : ℕ}

theorem universal_box [Fintype I] (high : 3 ≤ K.width) (width : 3 ≤ J.width)
    (U : Test J (Ink K (Glyph Q A)) I) (r : I) (ord : OrderedTest below U) (exactU : ∀ t, Accept U r t ↔ UnionInk K Q A t)
    (zero : s.head = 0) (stop : Effective.Stops M s) :
    boxFamily U r (loaded_SignedInk K M s k) := by
  obtain ⟨Z,f,L,inv⟩ := (loaded_iff M s zero k).mp stop
  obtain ⟨T,g,B,q,b,o,spec⟩ := raw_leaves J K L inv
  have guides (a : Bool × Bool) : Nonempty (Guide K J a.1 a.2) := guide_exists high width _ _
  let C : Guides K J := fun a => Classical.choice (guides a)
  let _ : ∀ a, Fintype (C a).State := fun a => (C a).fin
  let R := judge B q b C
  let F := fun i => jointly U r R (.inl i)
  refine ⟨_,fun _ => inferInstanceAs (Fintype (Bool × Option (I ⊕ Seats T C))),
    fun i => splitModes (F i),fun _ => (false,none),fun _ a => a.2.1.1,?_,?_⟩
  · have j (z) (a d : Ink K (Glyph Q A)) (g : below a d) (P) :
        R.act z a P → R.act z d P := by
      rcases z with i | (⟨i,t⟩|t)
      · have v : castGame a = castGame d := by
          cases a <;> cases d <;> simp only [below,castGame] at *
          · rw [g]
          all_goals rfl
        simp only [R,judge]
        rw [v]
        exact id
      · exact o i t _ _ g _
      · have v : castGame a = castGame d := by
          cases a <;> cases d <;> simp only [below,castGame] at *
          · rw [g]
          all_goals rfl
        simp only [R,judge]
        rw [v]
        exact id
    rintro i ⟨_,_|(_|z)⟩ a d g P
    · exact fun h => ⟨ord _ _ _ g _ h.1,j _ _ _ g _ h.2⟩
    · exact ord _ _ _ g _
    · exact j z a d g (fun b w => P (w.1,(b,some (.inr w.2.1)),w.2.2))
  intro X e m x
  have resultAt (l : X → Ink K (Glyph Q A)) (i : Bool) :
      Win (mixed e l (splitModes (F i)) (fun a => a.2.1.1)) true (x,false,none) ↔
        boxAt U r e x l ∧ answer B q b C e l x i :=
    (split_modes _ _ _ _ _).trans (joint_win _ _ _ _ _ _ _)
  constructor
  · intro l
    constructor
    · intro a
      have dom : Entire e l (wide K Q A) x := by
        intro t r
        have u := (exactU _).mp (box_resolution a t r)
        exact u
      obtain ⟨i,v,_⟩ := answer_correct B q b C m (spec X e m l).1 dom
      exact ⟨i,(resultAt l i).mpr ⟨a,v⟩⟩
    · rintro ⟨i,u⟩
      exact ((resultAt l i).mp u).1
  · intro i l a
    obtain ⟨baseAt,sign⟩ := a
    have dom : Entire e l (Readable K M) x := by
      intro t r
      obtain ⟨w,_,z⟩ := sign t r
      exact ⟨w,z⟩
    obtain ⟨j,v,u,t,r,w,k',y⟩ := answer_correct B q b C m (spec X e m l).2 dom
    obtain ⟨w',s',g'⟩ := sign t r
    obtain rfl := decoded_term (k'.trans g'.symm)
    obtain rfl := s' j y
    exact ⟨(resultAt l j).mpr ⟨baseAt,v⟩,fun z =>
      (Bool.not_eq_self j).mp (u trivial _ ((resultAt l _).mp z).2)⟩

end OrderedGraph
end Index
