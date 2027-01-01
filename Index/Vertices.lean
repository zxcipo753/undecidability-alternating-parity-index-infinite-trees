module
public import Index.Segments
@[expose] public section
namespace Index
open scoped Classical
variable {Q G A : Type}

def modeGlyph (b : Bool) : Glyph Q G := .inr (.inl b)
def unary (i a : ℕ) : Text Q G := List.replicate i (digit true) ++ List.replicate a (digit false)
def flagged (i a p : ℕ) : Text Q G :=
  List.replicate p mark ++ List.replicate (i-p) (digit true) ++ List.replicate a (digit false)

theorem plain_parts (c : Config Q G) (l i a j b : ℕ) :
    plain c l i a j b = firstField c l false ++ unary i a ++ [separatorGlyph] ++ unary j b := by
  simp [plain,field,restField,unary]

theorem test_parts (c : Config Q G) (l i a j b p q : ℕ) :
    testing c l i a j b p q = firstField c l true ++ flagged i a p ++ [separatorGlyph] ++
      flagged j b q := by simp [testing,flagged]

theorem build_flag (v : Bool) :
    Builds (fun P : Text Q G → Prop => ∃ i a p, 0 < i+a ∧ p ≤ i ∧ (p < i ↔ v = true) ∧
      P (flagged i a p)) := by
  cases v
  · apply build_eq (build_duo mark (digit false))
    intro P
    constructor
    · rintro ⟨i,a,b,h⟩
      exact ⟨i,a,i,b,le_rfl,by simp,by simpa [flagged] using h⟩
    · rintro ⟨i,a,p,b,e,m,h⟩
      have : p = i := by simp at m; omega
      subst p
      exact ⟨i,a,b,by simpa [flagged] using h⟩
  · apply build_eq (build_cat (build_cat (build_rep mark) (build_plus (digit true)))
      (build_rep (digit false)))
    intro P
    constructor
    · rintro ⟨p,n,z,a,h⟩
      exact ⟨p+n,a,p,by omega,by omega,by simp [z],by simpa [flagged] using h⟩
    · rintro ⟨i,a,p,_,_,m,h⟩
      exact ⟨p,i-p,Nat.sub_pos_of_lt (m.mpr rfl),a,h⟩

theorem build_initial (M : MachineRule Q G) :
    Builds (fun P => ∃ l, 0 < l ∧ P (firstField (initialConfig M) l false)) := by
  let x : Text Q G := [modeGlyph false,headCell M.initial M.zero]
  let y := plainCell Q M.zero
  have eq : ∀ n, firstField (initialConfig M) (n+1) false =
      x ++ List.replicate n y ++ [separatorGlyph] := by
    intro n
    simp [firstField,initialConfig,List.range_succ_eq_map,List.map_map,Function.comp_def,
      x,y,modeGlyph,headCell,plainCell]
  apply build_eq (build_cat (build_cat (build_fixed x) (build_rep y)) (build_one separatorGlyph))
  intro P
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,by omega,by rw [eq]; exact h⟩
  · rintro ⟨_|n,u,h⟩
    · omega
    · rw [eq] at h; exact ⟨n,h⟩

theorem build_start (M : MachineRule Q G) :
    Builds (fun P => ∃ x, Starts M x ∧ P x) := by
  apply build_eq (build_cat (build_cat (build_cat (build_initial M) (build_plus (digit false)))
    (build_one separatorGlyph)) (build_plus (digit false)))
  intro P
  constructor
  · rintro ⟨l,h,a,u,b,v,e⟩
    exact ⟨_,⟨l,a,b,⟨h,by omega,by omega⟩,rfl⟩,by simpa [plain_parts,unary] using e⟩
  · rintro ⟨_,⟨l,a,b,⟨h,u,v⟩,rfl⟩,e⟩
    change 0 < l at h
    exact ⟨l,h,a,by omega,b,by omega,by simpa [plain_parts,unary] using e⟩

variable [Fintype Q] [Fintype G]

theorem build_first (b : Bool) :
    Builds (fun P => ∃ (c : Config Q G), ∃ l, c.head < l ∧ P (firstField c l b)) := by
  apply build_eq (build_cat (build_cat (build_one (modeGlyph (Q := Q) (G := G) b))
    build_cells) (build_one separatorGlyph))
  intro P
  exact ⟨fun ⟨c,l,h,e⟩ => ⟨c,l,h,e⟩,fun ⟨c,l,h,e⟩ => ⟨c,l,h,e⟩⟩

theorem build_plain (Q G : Type) [Fintype Q] [Fintype G] :
    Builds (fun P : Text Q G → Prop => ∃ c l i a j b, Room c l i a j b ∧
      P (plain c l i a j b)) := by
  have u := build_duo (A := Glyph Q G) (digit true) (digit false)
  apply build_eq (build_cat (build_cat (build_cat (build_first false) u)
    (build_one separatorGlyph)) u)
  intro P
  constructor
  · rintro ⟨c,l,h,i,a,m,j,b,n,e⟩
    exact ⟨c,l,i,a,j,b,⟨h,m,n⟩,by rw [plain_parts]; exact e⟩
  · rintro ⟨c,l,i,a,j,b,⟨h,m,n⟩,e⟩
    rw [plain_parts] at e
    exact ⟨c,l,h,i,a,m,j,b,n,e⟩

theorem build_check (u v : Bool) :
    Builds (fun P : Text Q G → Prop => ∃ c l i a j b p q, Room c l i a j b ∧
      p ≤ i ∧ q ≤ j ∧ (p < i ↔ u = true) ∧ (q < j ↔ v = true) ∧ P (testing c l i a j b p q)) := by
  apply build_eq (build_cat (build_cat (build_cat (build_first true) (build_flag u))
    (build_one separatorGlyph)) (build_flag v))
  intro P
  constructor
  · rintro ⟨c,l,h,i,a,p,m,e,s,j,b,q,n,d,r,w⟩
    exact ⟨c,l,i,a,j,b,p,q,⟨h,m,n⟩,e,d,s,r,by rw [test_parts]; exact w⟩
  · rintro ⟨c,l,i,a,j,b,p,q,⟨h,m,n⟩,e,d,s,r,w⟩
    rw [test_parts] at w
    exact ⟨c,l,h,i,a,p,m,e,s,j,b,q,n,d,r,w⟩

theorem build_vertex (Q G : Type) [Fintype Q] [Fintype G] :
    Builds (fun P : Text Q G → Prop => ∃ x, Vertex x ∧ P x) := by
  apply build_eq (build_or (build_plain Q G) (build_union (fun u => build_union
    (fun v => build_check (Q := Q) (G := G) u v))))
  intro P
  constructor
  · rintro (⟨c,l,i,a,j,b,h,e⟩|⟨u,v,c,l,i,a,j,b,p,q,h,m,n,_,_,e⟩)
    · exact ⟨_,.ordinary c l i a j b h,e⟩
    · exact ⟨_,.check c l i a j b p q h m n,e⟩
  · rintro ⟨x,h,e⟩
    cases h with
    | ordinary c l i a j b h => exact Or.inl ⟨c,l,i,a,j,b,h,e⟩
    | check c l i a j b p q h m n =>
      exact Or.inr ⟨decide (p < i),decide (q < j),c,l,i,a,j,b,p,q,h,m,n,
        decide_eq_true_iff.symm,decide_eq_true_iff.symm,e⟩

theorem build_errors (Q G : Type) [Fintype Q] [Fintype G] :
    Builds (fun P : Text Q G → Prop => ∃ x, Errors x ∧ P x) := by
  apply build_eq (build_union (fun u => build_check (Q := Q) (G := G) u (!u)))
  intro P
  constructor
  · rintro ⟨u,c,l,i,a,j,b,p,q,h,m,n,s,t,e⟩
    refine ⟨_,⟨c,l,i,a,j,b,p,q,h,?_,rfl⟩,e⟩
    cases u <;> simp at s t <;> omega
  · rintro ⟨_,⟨c,l,i,a,j,b,p,q,h,w,rfl⟩,e⟩
    rcases w with ⟨rfl,t⟩|⟨t,rfl⟩
    · exact ⟨false,c,l,_,a,_,b,_,_,h,le_rfl,t.le,by simp,by simp [t],e⟩
    · exact ⟨true,c,l,_,a,_,b,_,_,h,t.le,le_rfl,by simp [t],by simp,e⟩

omit [Fintype Q] [Fintype G] in
theorem tagged_regular {L : List A → Prop} (b : Builds (fun P => ∃ x, L x ∧ P x)) :
    WordRegular (Tagged L) := by
  apply language_of (build_union (fun i : Bool => build_map b (fun a => (Sum.inl (i,a) : Sym A))))
  intro w
  rfl

theorem labels_regular (J : Band) (M : MachineRule Q G) :
    Regular (Positives J M) ∧ Regular (Negatives J M) :=
  ⟨⟨_,word_tree_regular J (tagged_regular (build_start M))⟩,
   ⟨_,word_tree_regular J (tagged_regular (build_errors Q G))⟩⟩

end Index
