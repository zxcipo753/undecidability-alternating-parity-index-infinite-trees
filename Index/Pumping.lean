module
public import Index.Words
@[expose] public section
namespace Index
variable {G Q : Type} {J : Band}

def field (x : List G) (a : G) (n : ℕ) (y : List G) := x ++ List.replicate n a ++ y

theorem delete_loop [Fintype Q] (B : Reader G Q) (x y : List G) (a : G) (n : ℕ)
    (large : Fintype.card Q ≤ n) (yes : Reads B (field x a n y)) :
    ∃ m < n, Reads B (field x a m y) := by
  classical
  let state := fun i : Fin (n+1) => (x ++ List.replicate i.val a).foldl B.next B.start
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt state (by simp; omega)
  obtain ⟨i,j,lt,e⟩ : ∃ i j : Fin (n+1), i < j ∧ state i = state j := by
    rcases lt_or_gt_of_ne ne with t|t
    · exact ⟨i,j,t,eq⟩
    · exact ⟨j,i,t,eq.symm⟩
  have split : ∀ k : Fin (n+1), Reads B (field x a (k.val+(n-j.val)) y) ↔
      B.final ((List.replicate (n-j.val) a ++ y).foldl B.next (state k)) := by
    intro k
    simp only [Reads,field,List.replicate_add,List.append_assoc,List.foldl_append,state]
  refine ⟨i.val + (n-j.val),by omega,(split i).mpr ?_⟩
  rw [e,← split,Nat.add_sub_of_le (by omega : j.val ≤ n)]
  exact yes

variable {W S T : List G → Prop} {R : List G → List G → Prop}

def Link (W : List G → Prop) (R : List G → List G → Prop) (x y : List G) :=
  W x ∧ W y ∧ R x y

def PrefixWitness (W S T : List G → Prop) (R : List G → List G → Prop) (n : ℕ) :=
  ∃ x y a start, S start ∧ Relation.ReflTransGen (Link W R) start (field x a n y) ∧
    ∀ m < n, ∃ check : ℕ → List G, Link W R (field x a m y) (check 0) ∧
      (∀ j < m, Link W R (check j) (check (j+1))) ∧ T (check m)

theorem computation_bound [Fintype Q] (B : Reader G Q) (inv : Invariant W S T R (Reads B))
    {n : ℕ} (p : PrefixWitness W S T R n) : n < Fintype.card Q := by
  obtain ⟨x,y,a,start,s,reach,probe⟩ := p
  have closed : ∀ u v, Link W R u v → Reads B u → Reads B v :=
    fun u v h => (inv.2.2 u v h.1 h.2.1 h.2.2).mp
  have run : ∀ v, Relation.ReflTransGen (Link W R) start v → Reads B v := by
    intro v h
    induction h with
    | refl => exact inv.1 start s
    | tail _ e ih => exact closed _ _ e ih
  by_contra! le
  obtain ⟨m,l,r⟩ := delete_loop B x y a n le (run _ reach)
  obtain ⟨check,first,step,err⟩ := probe m l
  have all : ∀ j ≤ m, Reads B (check j) := by
    intro j
    induction j with
    | zero => exact fun _ => closed _ _ first r
    | succ j ih => exact fun u => closed _ _ (step j u) (ih (by omega))
  exact inv.2.1 _ err (all m le_rfl)

theorem no_partition [Fintype G] (len : ∀ x y, R x y → x.length = y.length)
    (legalT : ∀ x, T x → W x) (runs : ∀ n, PrefixWitness W S T R n) :
    ¬ Partition J (wordTree J (Legal W R)) (wordTree J (Tagged S)) (wordTree J (Tagged T)) := by
  intro p
  obtain ⟨Y,fin,B,h⟩ := extract_invariant len legalT p
  exact Nat.lt_irrefl _ (computation_bound B h (runs (Fintype.card Y)))

theorem no_separator [Fintype G] [Fintype Q] (len : ∀ x y, R x y → x.length = y.length)
    (legalT : ∀ x, T x → W x) (legalS : ∀ x, S x → W x) (runs : ∀ n, PrefixWitness W S T R n)
    (H : Headers J (Letter J)) (B : Machine J Q) (q : Q) :
    ¬ Splits H (wordTree J (Legal W R)) (wordTree J (Tagged S)) (wordTree J (Tagged T)) B q := by
  intro e
  apply no_partition len legalT runs (extract_partition H B q _ e)
  rintro _ (⟨z,g,⟨i,x,p,rfl⟩,v,rfl⟩|⟨z,g,⟨i,x,p,rfl⟩,v,rfl⟩)
  · exact ⟨_,g,Or.inl ⟨i,x,legalS _ p,rfl⟩,v,rfl⟩
  · exact ⟨_,g,Or.inl ⟨i,x,legalT _ p,rfl⟩,v,rfl⟩

end Index
