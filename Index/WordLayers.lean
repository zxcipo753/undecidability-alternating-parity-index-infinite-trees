module
public import Index.Layers
@[expose] public section
namespace Index

variable {Q X Y : Type}

def listPair (x : Listing X) (y : Listing Y) : Listing (X × Y) := by
  letI := x.eq
  letI := y.eq
  exact ⟨x.states.flatMap (fun a => y.states.map (Prod.mk a)),fun z =>
    List.mem_flatMap.mpr ⟨z.1,x.all _,List.mem_map.mpr ⟨z.2,y.all _,rfl⟩⟩,inferInstance⟩

def listBool : Listing Bool := ⟨[false,true],by rintro (_|_) <;> simp,inferInstance⟩
def listFin (n : ℕ) : Listing (Fin n) := ⟨List.finRange n,List.mem_finRange,inferInstance⟩
def listEmpty : Listing Empty := ⟨[],fun x => x.elim,inferInstance⟩

@[instance_reducible] def enumerated (x : Listing X) : Fintype X :=
  letI := x.eq
  Fintype.ofList x.states x.all

def listBits (x : Listing X) : Listing (X → Bool) := by
  letI := x.eq
  letI := enumerated x
  refine ⟨assignments x.states,?_,inferInstance⟩
  intro v
  obtain ⟨w,m,e⟩ := assignments_cover x.states v
  exact (funext (fun i => e i (x.all i)) : w = v) ▸ m

-- A slice specifies the destination layer and two edge predicates.
-- A mark counts only on an edge that is present.
abbrev Slice (Q : Type) := (Q → Bool) × (Q → Q → Bool) × (Q → Q → Bool)
abbrev Cohort (Q : Type) := (Q → Bool) × (Q → Bool)

def ThreadHit (w : ℕ → Slice Q) :=
  ∃ (f : ℕ → Q) (n : ℕ), (∀ i ≥ n, (w i).1 (f (i+1)) = true ∧
    (w i).2.1 (f i) (f (i+1)) = true) ∧ Often (fun i => (w i).2.2 (f i) (f (i+1)) = true)

def insideLayer (s : Slice Q) (u : Cohort Q) (x y : Q) :=
  u.1 x = true ∧ s.1 y = true ∧ s.2.1 x y = true

variable [Fintype Q]

def nextGroup (s : Slice Q) (u : Cohort Q) (y : Q) : Bool :=
  decide (∃ x, u.1 x = true ∧ s.1 y = true ∧ s.2.1 x y = true)

def nextCredit (s : Slice Q) (u : Cohort Q) (y : Q) : Bool :=
  decide (∃ x, (u.1 x = true ∧ s.1 y = true ∧ s.2.1 x y = true) ∧
    (u.2 x = true ∨ s.2.2 x y = true))

def lostGroup (s : Slice Q) (u : Cohort Q) : Bool :=
  decide (∀ y, nextGroup s u y ≠ true)

def greenGroup (s : Slice Q) (u : Cohort Q) : Bool :=
  !lostGroup s u && decide (∀ y, nextGroup s u y = true → nextCredit s u y = true)

def moveGroup (s : Slice Q) (u : Cohort Q) : Cohort Q :=
  (if lostGroup s u then s.1 else nextGroup s u,
   if greenGroup s u then fun _ => false else nextCredit s u)

def subLayer (s : Slice Q) (v : Cohort Q) (b : Bool) : Slice Q :=
  (if b then v.2 else fun x => s.1 x && !v.1 x,s.2)

theorem group_iff (s : Slice Q) (u : Cohort Q) (y : Q) :
    nextGroup s u y = true ↔ ∃ x, insideLayer s u x y := decide_eq_true_iff

theorem credit_iff (s : Slice Q) (u : Cohort Q) (y : Q) :
    nextCredit s u y = true ↔ ∃ x, insideLayer s u x y ∧
      (u.2 x = true ∨ s.2.2 x y = true) := decide_eq_true_iff

theorem not_lost {s : Slice Q} {u : Cohort Q} {x y : Q} (r : insideLayer s u x y) :
    lostGroup s u ≠ true :=
  fun e => (decide_eq_true_iff.mp e) y ((group_iff _ _ _).mpr ⟨x,r⟩)

theorem keep_group {s : Slice Q} {u : Cohort Q} {x y : Q} (r : insideLayer s u x y) :
    (moveGroup s u).1 y = true := by
  simp only [moveGroup,ite_eq_right (not_lost r)]
  exact (group_iff _ _ _).mpr ⟨x,r⟩

theorem keep_credit {s : Slice Q} {u : Cohort Q} {x y : Q} (r : insideLayer s u x y)
    (ng : greenGroup s u ≠ true) (a : u.2 x = true ∨ s.2.2 x y = true) :
    (moveGroup s u).2 y = true := by
  simp only [moveGroup,ite_eq_right ng]
  exact (credit_iff _ _ _).mpr ⟨x,r,a⟩

theorem credit_subset {s : Slice Q} {u : Cohort Q} {y : Q} (a : (moveGroup s u).2 y = true) :
    s.1 y = true ∧ (moveGroup s u).1 y = true := by
  have c : nextCredit s u y = true := by
    unfold moveGroup at a
    simp only at a
    split at a
    · contradiction
    · exact a
  obtain ⟨x,r,_⟩ := (credit_iff _ _ _).mp c
  exact ⟨r.2.1,keep_group r⟩

theorem sublayer_subset (s : Slice Q) (u : Cohort Q) (b : Bool) (y : Q)
    (m : (subLayer s (moveGroup s u) b).1 y = true) : s.1 y = true := by
  cases b
  · simp [subLayer] at m
    exact m.1
  · exact (credit_subset m).1

def layerSet (p : Q → Bool) : Finset Q := Finset.univ.filter (fun x => p x = true)

theorem layer_mem (p : Q → Bool) (x : Q) : x ∈ layerSet p ↔ p x = true := by
  simp [layerSet]

theorem sublayer_smaller {s : Slice Q} {u : Cohort Q} (nl : lostGroup s u ≠ true) (b : Bool) :
    (layerSet (subLayer s (moveGroup s u) b).1).card < (layerSet s.1).card := by
  have priv : ∃ y, nextGroup s u y = true ∧ (moveGroup s u).2 y ≠ true := by
    by_cases green : greenGroup s u = true
    · have ne : ∃ y, nextGroup s u y = true := by
        by_contra no
        exact nl (decide_eq_true_iff.mpr (fun y h => no ⟨y,h⟩))
      obtain ⟨y,r⟩ := ne
      exact ⟨y,r,by simp [moveGroup,green]⟩
    · by_contra no
      apply green
      unfold greenGroup
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      refine ⟨by simpa using nl,?_⟩
      intro y r
      by_contra bad
      exact no ⟨y,r,by simpa only [moveGroup,ite_eq_right green] using bad⟩
  obtain ⟨y,r,out⟩ := priv
  obtain ⟨x,e⟩ := (group_iff _ _ _).mp r
  apply Finset.card_lt_card
  constructor
  · intro z m
    exact (layer_mem _ _).mpr (sublayer_subset s u b z ((layer_mem _ _).mp m))
  · intro sub
    have bad := (layer_mem _ y).mp (sub ((layer_mem _ y).mpr e.2.1))
    cases b
    · simp [subLayer,keep_group e] at bad
    · exact out bad

end Index
