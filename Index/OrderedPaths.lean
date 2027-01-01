module
public import Index.RawCover
public import Index.LoadedInk
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
structure Guide (K J : Band) (b i : Bool) where
  State : Type
  fin : Fintype State
  B : Test J (Marked K) State
  q : State
  thin : if i = !b then slender B else slender (dualTest B)
  ok : ∀ g d, Accept B q (withMarks g d) ↔ (result b g d ↔ i = true)

theorem guide_exists (high : 3 ≤ K.width) (width : 3 ≤ J.width) (b i : Bool) : Nonempty (Guide K J b i) := by
  obtain ⟨Y,f,B,q,l,lin,s,o,k,t⟩ := slim_path high b
  have small : l.length < J.width := by omega
  by_cases z : i = !b
  · obtain ⟨C,r,a⟩ := two_slim s o small (b := true) lin q
    exact ⟨⟨_,f,C,q,by rw [ite_eq_left z]; exact r,fun g d =>
      (a _).trans ((t g d).trans (by simp [z]))⟩⟩
  · have same : i = b := by cases i <;> cases b <;> simp_all
    have ds : Supports (dualTest B) l := fun x a _ _ h n e =>
      n (s x a _ _ (fun w e y v => y (h w e v)) e)
    obtain ⟨C,r,a⟩ := two_slim ds o small (b := false) (slim_dual lin) q
    refine ⟨⟨_,f,C,q,by rw [ite_eq_right z]; exact r,fun g d =>
      (a _).trans ((negative_exact B q _).trans ((not_congr (t g d)).trans ?_))⟩⟩
    cases b <;> simp [same]

def padded (B : Test J (Marked K) Q) : Test J (Offers K) (Stage Q) where
  delta z a P := match z.1 with
    | none => ∃ i, a.2 i ∧ B.delta z.2 (a.1,i) fun w =>
        P (false,(some w.1,w.2.1),w.2.2)
    | some d => P (d,(none,z.2),base J)
  mono z a _ _ h := by
    cases z.1
    · exact fun ⟨i,r,t⟩ => ⟨i,r,B.mono _ _ _ _ (fun _ => h _) t⟩
    · exact h _

theorem padded_linear {B : Test J (Marked K) Q} (h : slender B) :
    LinearDirections (padded B) := by
  rintro ⟨_|d,q⟩ a P t
  · obtain ⟨i,v,u⟩ := t
    obtain ⟨w,p,r⟩ := h q (a.1,i) (fun w => P (false,(some w.1,w.2.1),w.2.2)) u
    exact ⟨fun _ => ((some w.1,w.2.1),w.2.2),i,v,r _ ⟨p,rfl⟩⟩
  · exact ⟨fun _ => ((none,q),base J),t,rfl⟩

def locked (B : Test J (Marked K) Q) := pull (padded B)
  (fun a : Offers K => (a.1,fun i => a.2 i ∧ SingletonAt a.2))

theorem locked_linear {B : Test J (Marked K) Q} (h : slender (dualTest B)) :
    LinearDirections (dualTest (locked B)) := by
  rintro ⟨_|d,q⟩ a P t
  · by_cases ne : ∃ i, a.2 i ∧ SingletonAt a.2
    · obtain ⟨i,v,s⟩ := ne
      have u : (dualTest B).delta q (a.1,i)
          (fun w => P (false,(some w.1,w.2.1),w.2.2)) :=
        fun n => t ⟨i,⟨v,s⟩,n⟩
      obtain ⟨w,p,r⟩ := h _ _ _ u
      refine ⟨fun _ => ((some w.1,w.2.1),w.2.2),?_⟩
      rintro ⟨j,⟨l,_⟩,g⟩
      obtain rfl := s j i l v
      exact r (fun z => P (false,(some z.1,z.2.1),z.2.2) ∧
        ((some w.1,w.2.1),w.2.2) = ((some z.1,z.2.1),z.2.2)) ⟨p,rfl⟩ g
    · exact ⟨fun _ => ((none,q),base J),fun ⟨i,g,_⟩ => ne ⟨i,g⟩⟩
  · exact ⟨fun _ => ((none,q),base J),fun n => t (fun z => n ⟨z,rfl⟩)⟩

theorem padded_tree (B : Test J (Marked K) Q) (q : Q) (t : Tree (Offers K))
    (d : Tree Bool) (h : ∀ u i, (t (slot u)).2 i ↔ i = d u) :
    Accept (padded B) (none,q) t ↔
      Accept B q (withMarks (fun u => (t (slot u)).1) d) := by
  conv => lhs; rw [← all_encode t,← collapse_exact]
  let f := fun z : Pos Q => (z.1,((none : Option Bool),z.2))
  apply embed (run_bound B _) f (by rintro ⟨_,_⟩ ⟨_,_⟩; simp [f]) _ ([],q)
  rintro ⟨u,y⟩ P
  have bot : ∀ c : Color J, max c (base J) = c :=
    fun c => max_eq_left (show (base J).val ≤ c.val from Nat.zero_le _)
  change B.delta y ((t (slot u)).1,d u) (fun z =>
    P (color J z.2.2) (z.1::u,(none,z.2.1))) ↔
    ∃ i, (t (slot u)).2 i ∧ B.delta y ((t (slot u)).1,i) (fun z =>
      P (color J (max z.2.2 (base J))) (z.1::u,(none,z.2.1)))
  simp only [h,bot,exists_eq_left]


variable {l : X → Letter K}
variable {b i : Bool}
def audition (G : Guide K J b i) (e : Edges X) (l : X → Letter K) (s : X → Bool → Prop) (x : X) :=
  Win (choiceGame (directionMode b i) e (fun y => (l y,s y)) (padded G.B)) true (x,none,G.q)

theorem audition_sound (G : Guide K J b i) (m : FullEdges e) (s : X → Bool → Prop) (d : X → Bool)
    (u : ∀ t, Resolution e x t → ∀ v j, s (t (slot v)) j ↔ j = d (t (slot v))) :
    audition G e l s x → (verdict e x b l d ↔ i = true) := by
  let L := fun y => ((l y,s y) : Offers K)
  have eq (t) (r : Resolution e x t) :
      Accept (padded G.B) (none,G.q) (L ∘ t) ↔ (rawResult b l d t ↔ i = true) :=
    (padded_tree G.B G.q _ _ (u _ r)).trans (G.ok _ _)
  rw [verdict_iff,audition]
  by_cases k : i = !b
  · have h := G.thin
    rw [ite_eq_left k] at h
    rw [show directionMode b i = true from decide_eq_true k]
    intro a
    obtain ⟨t,r,v⟩ := choice_resolve m (padded_linear h) a
    exact ⟨t,r,(eq t r).mp v⟩
  rw [show directionMode b i = false from decide_eq_false k]
  exact fun a t r => (eq t r).mp (box_resolution a t r)

theorem audition_complete (G : Guide K J b i) (m : FullEdges e) (s : X → Bool → Prop) (d : X → Bool)
    (u : ∀ t, Resolution e x t → ∀ v, s (t (slot v)) (d (t (slot v)))) :
    (verdict e x b l d ↔ i = true) → audition G e l s x := by
  let S := fun y j => j = d y ∧ s y j
  let L := fun y => ((l y,S y) : Offers K)
  have target (t) (r : Resolution e x t) :
      Accept (locked G.B) (none,G.q) (L ∘ t) ↔ (rawResult b l d t ↔ i = true) := by
    let T : Tree (Offers K) := fun v => (l (t v),fun j => S (t v) j ∧ SingletonAt (S (t v)))
    have a (v j) : (T (slot v)).2 j ↔ j = d (t (slot v)) :=
      ⟨fun h => h.1.1,by rintro rfl; exact ⟨⟨rfl,u t r v⟩,fun _ _ h g => h.1.trans g.1.symm⟩⟩
    exact (padded_tree G.B G.q T _ a).trans (G.ok _ _)
  rw [verdict_iff,audition]
  intro h
  suffices Win (choiceGame (directionMode b i) e L (locked G.B)) true (x,none,G.q) by
    apply increasing _ this
    rintro ⟨y,o,q⟩ P
    cases o
    · exact fun ⟨j,v,w⟩ => ⟨j,v.1.2,w⟩
    · exact id
  by_cases k : i = !b
  · rw [show directionMode b i = true from decide_eq_true k] at *
    obtain ⟨t,r,w⟩ := h
    exact choice_lift r ((target t r).mpr w)
  have lin := G.thin
  rw [ite_eq_right k] at lin
  rw [show directionMode b i = false from decide_eq_false k] at *
  exact (all_choices m (locked_linear lin)).mpr fun t r => (target t r).mpr (h t r)

end OrderedGraph
end Index
