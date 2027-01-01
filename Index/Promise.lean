module
public import Index.Lockstep
@[expose] public section
namespace Index
open scoped Classical
variable {Q G : Type} {J : Band}

theorem forward_vertices (M : MachineRule Q G) {x y : Text Q G} (h : Forward M x y) :
    Vertex x ∧ Vertex y := by
  cases h with
  | run c d l i a j b e s t =>
    exact ⟨.ordinary _ _ _ _ _ _ ⟨s,by omega,by omega⟩,.ordinary _ _ _ _ _ _ ⟨t,by omega,by omega⟩⟩
  | enter c l i a j b m =>
    exact ⟨.ordinary _ _ _ _ _ _ m,.check _ _ _ _ _ _ _ _ m (Nat.zero_le _) (Nat.zero_le _)⟩
  | tick c l i a j b p q m u v =>
    exact ⟨.check _ _ _ _ _ _ _ _ m u.le v.le,.check _ _ _ _ _ _ _ _ m u v⟩

theorem swap_zip (x y : List G) : (x.zip y).map Prod.swap = y.zip x := by
  induction x generalizing y with
  | nil => simp
  | cons a x ih => cases y <;> simp [ih]

variable [Fintype Q] [Fintype G]

theorem build_forward (M : MachineRule Q G) :
    Builds (fun P => ∃ x y, Forward M x y ∧ P (x.zip y)) := by
  apply build_eq (build_or (build_paired_run M)
    (build_or (build_paired_enter Q G) (build_paired_tick Q G)))
  intro P
  constructor
  · rintro (⟨c,d,l,i,a,j,b,e,u,v,h⟩|⟨c,l,i,a,j,b,m,h⟩|⟨c,l,i,a,j,b,p,q,m,u,v,h⟩)
    · exact ⟨_,_,.run c d l i a j b e u v,h⟩
    · exact ⟨_,_,.enter c l i a j b m,h⟩
    · exact ⟨_,_,.tick c l i a j b p q m u v,h⟩
  · rintro ⟨x,y,e,h⟩
    cases e with
    | run c d l i a j b e u v => exact Or.inl ⟨c,d,l,i,a,j,b,e,u,v,h⟩
    | enter c l i a j b m => exact Or.inr (Or.inl ⟨c,l,i,a,j,b,m,h⟩)
    | tick c l i a j b p q m u v => exact Or.inr (Or.inr ⟨c,l,i,a,j,b,p,q,m,u,v,h⟩)

theorem build_links (M : MachineRule Q G) :
    Builds (fun P => ∃ x y, Vertex x ∧ Vertex y ∧ (x = y ∨ Edge M x y) ∧ P (x.zip y)) := by
  have f := build_forward M
  apply build_eq (build_or (build_map (build_vertex Q G) (fun a => (a,a)))
    (build_or f (build_map f Prod.swap)))
  intro P
  constructor
  · rintro (⟨x,v,h⟩|⟨x,y,e,h⟩|⟨x,y,e,h⟩)
    · exact ⟨x,x,v,v,Or.inl rfl,by rwa [duplicate_word]⟩
    · have d := forward_vertices M e
      exact ⟨x,y,d.1,d.2,Or.inr (Or.inl e),h⟩
    · have d := forward_vertices M e
      exact ⟨y,x,d.2,d.1,Or.inr (Or.inr e),by simpa only [swap_zip] using h⟩
  · rintro ⟨x,y,v,_,rfl|(e|e),h⟩
    · rw [duplicate_word] at h; exact Or.inl ⟨x,v,h⟩
    · exact Or.inr (Or.inl ⟨x,y,e,h⟩)
    · exact Or.inr (Or.inr ⟨y,x,e,by simpa only [swap_zip] using h⟩)

theorem legal_regular (M : MachineRule Q G) : WordRegular (Legal Vertex (Edge M)) := by
  have low := build_union (fun i : Bool => build_map (build_vertex Q G)
    (fun a => (Sum.inl (i,a) : Sym (Glyph Q G))))
  have high := build_map (build_links M) (fun z => (Sum.inr z : Sym (Glyph Q G)))
  exact language_of (build_or low high) (fun _ => Iff.rfl)

theorem regular_promise (J : Band) (M : MachineRule Q G) :
    Regular (Domain J M) ∧ Regular (Positives J M) ∧ Regular (Negatives J M) :=
  ⟨⟨_,word_tree_regular J (legal_regular M)⟩,labels_regular J M⟩

theorem signed_regular (J : Band) (M : MachineRule Q G) (i : Bool) :
    Regular (forcedTerms M (tags J) i) := by
  obtain ⟨d,s,t⟩ := regular_promise J M
  exact forced_regular J M d s t i

-- This is a pointwise existence statement about alternating presentations.
-- It makes no assertion about a computable map on machine descriptions.
theorem binary_machine (width : 3 ≤ J.width) (M : MachineRule Q G) :
    ∃ L : Tree Bool → Prop, Recognizes (larger J) L ∧ (Recognizes J L ↔ Halts M) :=
  binary_from_signed width M (signed_regular J M)

theorem minimum_machine (width : 3 ≤ J.width) (M : MachineRule Q G) :
    ∃ L : Tree Bool → Prop, Recognizes (larger J) L ∧
      (Minimum L J.width ↔ Halts M) ∧ (Minimum L (J.width+1) ↔ ¬ Halts M) :=
  minimum_from_signed width M (signed_regular J M)

end Index
