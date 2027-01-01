module
public import Index.Admissible
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {Q G : Type} [Fintype Q] [Fintype G]

-- Allow any finite lower word here. The extra words, including malformed
-- configurations, are harmless since each reader assigns them a bit.
def enlargedLeaf (J : Band) (_ : MachineRule Q G) : Board J → Prop :=
  Above (fun _ : Text Q G => True)

def allWords (A : Type) : Reader A Unit := ⟨(),fun _ _ => (),fun _ => True⟩

theorem enlarged_test (J : Band) (M : MachineRule Q G) : Recognizes J (enlargedLeaf J M) :=
  above_test (allWords (Glyph Q G)) J

theorem enlarged_sub (J : Band) (M : MachineRule Q G) (t : Board J) (h : Domain J M t) :
    enlargedLeaf J M t := by
  obtain ⟨z,l,p⟩ := spine_of_tree h
  apply (above_exact (allWords (Glyph Q G)) p).mpr
  rcases l with ⟨i,x,_,rfl⟩|⟨x,y,_,_,e,rfl⟩
  · exact ⟨x,(below_tag _ _ _).mpr rfl,trivial⟩
  · have len := e.elim (congrArg List.length) (edge_length M x y)
    exact ⟨x,(below_edge x x y len).mpr (Or.inl rfl),trivial⟩

theorem enlarged_bits (J : Band) (M : MachineRule Q G) (h : Halts M) :
    ∃ L : Bool → Board J → Prop, (∀ i, Recognizes J (L i)) ∧
    (∀ t, enlargedLeaf J M t → ∃ i, L i t) ∧
    ∀ t, Domain J M t → ∃ i, (Positives J M t → i = true) ∧ (Negatives J M t → i = false) ∧
      ∀ j, L j t ↔ j = i := by
  obtain ⟨Y,fin,B,inv⟩ := (invariant_iff M).mp h
  let L := fun i : Bool => if i then Above (J := J) (Reads B) else Above (Reads (flipReader B))
  obtain ⟨s,t,d⟩ := upward_partition J (edge_length M) B inv (L true) (L false)
    (fun _ _ => above_exact B) (fun _ _ => above_exact (flipReader B))
  refine ⟨L,?_,?_,partition_leaf (L := L) s t d⟩
  · intro i
    cases i
    · exact above_test _ _
    · exact above_test _ _
  · rintro t ⟨k,x,r,_⟩
    by_cases m : Reads B x
    · exact ⟨true,k,x,r,m⟩
    · exact ⟨false,k,x,r,m⟩

end Index
