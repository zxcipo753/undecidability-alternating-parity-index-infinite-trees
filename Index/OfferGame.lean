module
public import Index.PaddedPaths
public import Index.HubChoice
public import Index.BoxInstances
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

def directionMode (b i : Bool) := decide (i = !b)

def rawResult (b : Bool) (l : X → Letter J) (d : X → Bool) (t : Tree X) :=
  result b (skeleton (l ∘ t)) (fun u => d (t (slot u)))

def verdict (e : Edges X) (x : X) (b : Bool) (l : X → Letter J) (d : X → Bool) :=
  gather (!b) (Resolution e x) (rawResult b l d)

theorem verdict_iff (e : Edges X) (x : X) (b i : Bool) (l : X → Letter J) (d : X → Bool) :
    (verdict e x b l d ↔ i = true) ↔ gather (directionMode b i) (Resolution e x)
      (fun t => rawResult b l d t ↔ i = true) := by
  cases b <;> cases i <;> simp [directionMode,verdict,gather]

theorem verdict_real (m : FullEdges e) (x : X) (b : Bool) (l : X → Letter J) (d : X → Bool) :
    ∃ t, Resolution e x t ∧ (rawResult b l d t ↔ verdict e x b l d) := by
  obtain ⟨t,r⟩ := pick_tree m x
  cases b
  · by_cases h : verdict e x false l d
    · obtain ⟨v,w,p⟩ := h
      exact ⟨v,w,iff_of_true p ⟨v,w,p⟩⟩
    exact ⟨t,r,iff_of_false (fun a => h ⟨t,r,a⟩) h⟩
  · by_cases h : verdict e x true l d
    · exact ⟨t,r,iff_of_true (h _ r) h⟩
    have n : ¬ ∀ t, Resolution e x t → rawResult true l d t := h
    push Not at n
    obtain ⟨v,w,p⟩ := n
    exact ⟨v,w,iff_of_false p h⟩

variable {b i : Bool}
def audition (G : Guide J b i) (e : Edges X) (l : X → Letter J) (s : X → Bool → Prop) (x : X) :=
  Win (choiceGame (directionMode b i) e (fun y => (l y,s y)) (padded G.B)) true (x,none,G.q)

theorem audition_sound (G : Guide J b i) (m : FullEdges e) (s : X → Bool → Prop) (d : X → Bool)
    (u : ∀ t, Resolution e x t → ∀ v j, s (t (slot v)) j ↔ j = d (t (slot v))) :
    audition G e l s x → (verdict e x b l d ↔ i = true) := by
  let L := fun y => ((l y,s y) : Offers J)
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

theorem audition_complete (G : Guide J b i) (m : FullEdges e) (s : X → Bool → Prop) (d : X → Bool)
    (u : ∀ t, Resolution e x t → ∀ v, s (t (slot v)) (d (t (slot v)))) :
    (verdict e x b l d ↔ i = true) → audition G e l s x := by
  let S := fun y j => j = d y ∧ s y j
  let L := fun y => ((l y,S y) : Offers J)
  have target (t) (r : Resolution e x t) :
      Accept (locked G.B) (none,G.q) (L ∘ t) ↔ (rawResult b l d t ↔ i = true) := by
    let T : Tree (Offers J) := fun v => (l (t v),fun j => S (t v) j ∧ SingletonAt (S (t v)))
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

end SerialProof
end Index
