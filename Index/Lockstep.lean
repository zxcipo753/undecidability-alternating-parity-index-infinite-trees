module
public import Index.Pairs
@[expose] public section
namespace Index
open scoped Classical
variable {Q G A : Type}

theorem duplicate_word (l : List A) : l.zip l = l.map (fun a => (a,a)) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem first_pair (c d : Config Q G) (l : ℕ) (i j : Bool) :
    (firstField c l i).zip (firstField d l j) =
      [(modeGlyph i,modeGlyph j)] ++ (cellWord c l).zip (cellWord d l) ++
        [(separatorGlyph,separatorGlyph)] := by
  change (([modeGlyph i] ++ cellWord c l) ++ [separatorGlyph]).zip
    (([modeGlyph j] ++ cellWord d l) ++ [separatorGlyph]) = _
  rw [List.zip_append (by simp [cellWord]),List.zip_append (by simp)]
  rfl

theorem pair_fields {x y a b : Text Q G} (p : x.length = y.length) (r : a.length = b.length)
    (v w : Text Q G) :
    (x ++ a ++ [separatorGlyph] ++ v).zip (y ++ b ++ [separatorGlyph] ++ w) =
    x.zip y ++ a.zip b ++ [(separatorGlyph,separatorGlyph)] ++ v.zip w := by
  rw [List.zip_append (by simp [p,r]),List.zip_append (by simp [p,r]),List.zip_append p]
  rfl

theorem build_increment (Q G : Type) :
    Builds (fun P : List (Twin Q G) → Prop => ∃ i a,
      P ((unary i (a+1)).zip (unary (i+1) a))) := by
  apply build_eq (build_cat (build_cat (build_rep (digit true,digit true))
    (build_one (digit false,digit true))) (build_rep (digit false,digit false)))
  intro P
  have e : ∀ i a, (unary (Q := Q) (G := G) i (a+1)).zip (unary (Q := Q) (G := G) (i+1) a) =
      List.replicate i (digit true,digit true) ++ [(digit false,digit true)] ++
      List.replicate a (digit false,digit false) := by
    intro i a
    unfold unary
    rw [List.replicate_succ' (n := i),List.append_assoc,List.replicate_succ (n := a),
      List.zip_append (by simp)]
    simp [List.zip_replicate]
  simp only [e]

theorem build_tick_field (Q G : Type) :
    Builds (fun P : List (Twin Q G) → Prop => ∃ i a p, p < i ∧
      P ((flagged i a p).zip (flagged i a (p+1)))) := by
  apply build_eq (build_cat (build_cat (build_cat (build_rep (mark,mark))
    (build_one (digit true,mark))) (build_rep (digit true,digit true)))
    (build_rep (digit false,digit false)))
  intro P
  have e : ∀ i a p, p < i →
      (flagged (Q := Q) (G := G) i a p).zip (flagged (Q := Q) (G := G) i a (p+1)) =
      List.replicate p (mark,mark) ++ [(digit true,mark)] ++
        List.replicate (i-(p+1)) (digit true,digit true) ++ List.replicate a (digit false,digit false) := by
    intro i a p h
    unfold flagged
    rw [List.zip_append (by simp; omega),List.replicate_succ' (n := p),List.append_assoc,
      show i-p = (i-(p+1))+1 by omega,List.replicate_succ (n := i-(p+1)),
      List.zip_append (by simp)]
    simp [List.zip_replicate]
  constructor
  · rintro ⟨p,n,a,h⟩
    refine ⟨p+1+n,a,p,by omega,?_⟩
    rw [e _ _ _ (by omega),Nat.add_sub_cancel_left]
    exact h
  · rintro ⟨i,a,p,l,h⟩
    rw [e i a p l] at h
    exact ⟨p,_,a,h⟩

variable [Fintype Q] [Fintype G]

theorem build_same_first (i j : Bool) :
    Builds (fun P : List (Twin Q G) → Prop => ∃ c l, c.head < l ∧
      P ((firstField c l i).zip (firstField c l j))) := by
  apply build_eq (build_cat (build_cat (build_one (modeGlyph i,modeGlyph j))
    (build_map (build_cells (Q := Q) (G := G)) (fun x => (x,x))))
    (build_one (separatorGlyph,separatorGlyph)))
  intro P
  simp only [first_pair,duplicate_word]

theorem build_paired_run (M : MachineRule Q G) :
    Builds (fun P => ∃ c d l i a j b, stepConfig M c = some d ∧ c.head < l ∧ d.head < l ∧
      P ((plain c l i (a+1) j (b+1)).zip (plain d l (i+1) a (j+1) b))) := by
  have first : Builds (fun P => ∃ c d l, stepConfig M c = some d ∧ c.head < l ∧ d.head < l ∧
      P ((firstField c l false).zip (firstField d l false))) := by
    apply build_eq (build_cat (build_cat (build_one (modeGlyph false,modeGlyph false))
      (build_run_cells M)) (build_one (separatorGlyph,separatorGlyph)))
    intro P
    simp only [first_pair]
  have u := build_increment Q G
  apply build_eq (build_cat (build_cat (build_cat first u) (build_one (separatorGlyph,separatorGlyph))) u)
  intro P
  have e : ∀ (c d : Config Q G) l i a j b,
      (plain c l i (a+1) j (b+1)).zip (plain d l (i+1) a (j+1) b) =
      (firstField c l false).zip (firstField d l false) ++
      (unary i (a+1)).zip (unary (i+1) a) ++ [(separatorGlyph,separatorGlyph)] ++
      (unary j (b+1)).zip (unary (j+1) b) := by
    intro c d l i a j b
    rw [plain_parts,plain_parts,pair_fields (by simp [firstField]) (by simp [unary]; omega)]
  simp only [e]
  exact ⟨fun ⟨c,d,l,s,h,k,i,a,j,b,z⟩ => ⟨c,d,l,i,a,j,b,s,h,k,z⟩,
    fun ⟨c,d,l,i,a,j,b,s,h,k,z⟩ => ⟨c,d,l,s,h,k,i,a,j,b,z⟩⟩

theorem build_paired_enter (Q G : Type) [Fintype Q] [Fintype G] :
    Builds (fun P : List (Twin Q G) → Prop => ∃ c l i a j b, Room c l i a j b ∧
      P ((plain c l i a j b).zip (testing c l i a j b 0 0))) := by
  have u : Builds (fun P : List (Twin Q G) → Prop => ∃ i a, 0 < i+a ∧
      P ((unary i a).zip (flagged i a 0))) := by
    apply build_eq (build_map (build_duo (A := Glyph Q G) (digit true) (digit false)) (fun z => (z,z)))
    intro P
    simp [unary,flagged,duplicate_word]
  apply build_eq (build_cat (build_cat (build_cat (build_same_first false true) u)
    (build_one (separatorGlyph,separatorGlyph))) u)
  intro P
  constructor
  · rintro ⟨c,l,h,i,a,r,j,b,s,e⟩
    refine ⟨c,l,i,a,j,b,⟨h,r,s⟩,?_⟩
    rw [plain_parts,test_parts,pair_fields (by simp [firstField]) (by simp [unary,flagged])]
    exact e
  · rintro ⟨c,l,i,a,j,b,⟨h,r,s⟩,e⟩
    rw [plain_parts,test_parts,pair_fields (by simp [firstField]) (by simp [unary,flagged])] at e
    exact ⟨c,l,h,i,a,r,j,b,s,e⟩

theorem build_paired_tick (Q G : Type) [Fintype Q] [Fintype G] :
    Builds (fun P : List (Twin Q G) → Prop => ∃ c l i a j b p q,
      Room c l i a j b ∧ p < i ∧ q < j ∧
      P ((testing c l i a j b p q).zip (testing c l i a j b (p+1) (q+1)))) := by
  have u := build_tick_field Q G
  apply build_eq (build_cat (build_cat (build_cat (build_same_first true true) u)
    (build_one (separatorGlyph,separatorGlyph))) u)
  intro P
  constructor
  · rintro ⟨c,l,h,i,a,p,r,j,b,q,s,e⟩
    refine ⟨c,l,i,a,j,b,p,q,⟨h,by omega,by omega⟩,r,s,?_⟩
    rw [test_parts,test_parts,pair_fields rfl (by simp [flagged]; omega)]
    exact e
  · rintro ⟨c,l,i,a,j,b,p,q,⟨h,_,_⟩,r,s,e⟩
    rw [test_parts,test_parts,pair_fields rfl (by simp [flagged]; omega)] at e
    exact ⟨c,l,h,i,a,p,r,j,b,q,s,e⟩

end Index
