module
public import Index.SideQueries
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {D : Type}

def acceptedAdvice (B : Test K A Q) (q : Q) (letter : D → A) (row : D → Advice K Q)
    (i : Bool) : Condition A D := fun e x s =>
  ∃ l, (∀ z, s z (.inr (i,l z))) ∧ common e x (letter ∘ l) B q (row ∘ l)

theorem advice_query [Fintype A] [Fintype D] [Fintype Q] (Z : Type)
    (o : List (Bit A D)) (B : Test K A Q) (q : Q) (letter : D → A)
    (row : D → Advice K Q) (i : Bool) {c : Pair J true}
    (adj : color J c.high = color J c.low+1) :
    detects J Z o (acceptedAdvice B q letter row i) := by
  let j := fun y : D => (Sum.inr (i,y) : Bit A D)
  let P := fun s : Bit A D → Prop => ∃ y, s (j y) ∧ (row y q).1
  obtain ⟨a,r,v⟩ := side_formula Z o (letter_test J P) () (fun _ => true)
    (fun _ _ _ h _ ⟨y,w,k⟩ => ⟨y,h _ w,k⟩)
  obtain ⟨p,n,u⟩ := track_query Z o j (traceTest B letter row c) (fun _ => false)
    none (fun _ h => h.2 i)
  refine ⟨.conj a p,⟨⟨r.1,n.1⟩,r.2,n.2⟩,fun X M x h e => ?_⟩
  change (interp M a Empty.elim x ∧ interp M p Empty.elim x) ↔ _
  rw [v,u X M x h e,one_step (mixed_bound _ _ _ _)]
  constructor
  · rintro ⟨⟨y,k,w⟩,l,m,t⟩
    have d := e.2 i _ y _ k (m _)
    subst y
    exact ⟨l,m,(serial_trace_exact (letter := letter) (row := row) (t := l)
      (reaches_side _ _) adj).mpr ⟨w,t⟩⟩
  · rintro ⟨l,m,t⟩
    obtain ⟨w,k⟩ := (serial_trace_exact (letter := letter) (row := row) (t := l)
      (B := B) (q := q) (reaches_side _ _) adj).mp t
    exact ⟨⟨_,m _,w⟩,l,m,k⟩

variable {L : Bool → Band} {S : Bool → Type}

def bothRows (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i) : Condition A (Tape A L S) :=
  fun e x s => ∀ i, acceptedAdvice (B i) (q i) Prod.fst (fun y : Tape A L S => y.2 i) i e x s

theorem pair_query [Fintype A] [∀ i, Fintype (S i)] (Z : Type)
    (o : List (Bit A (Tape A L S))) (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i)
    (width : 3 ≤ J.width) :
    detects J Z o (bothRows B q) := by
  obtain ⟨c,h⟩ := adjacent_pair width true
  let P : Bool → Condition A (Tape A L S) := fun i => acceptedAdvice (B i) (q i) Prod.fst (fun y : Tape A L S => y.2 i) i
  have a : ∀ i, detects J Z o (P i) := fun i =>
    advice_query Z o (B i) (q i) Prod.fst (fun y : Tape A L S => y.2 i) i h
  obtain ⟨t,n,v⟩ := detects_and (a false) (a true)
  refine ⟨t,n,fun X M x m e => (v X M x m e).trans ?_⟩
  exact ⟨fun g i => by cases i; exact g.1; exact g.2,fun g => ⟨g false,g true⟩⟩

def differs (f : D → A) (i : Bool) : Condition A D := fun _ _ s =>
  ∃ z a b, s z (.inl a) ∧ s z (.inr (i,b)) ∧ a ≠ f b

theorem difference_query [Fintype A] [Fintype D] (Z : Type) (J : Band)
    (o : List (Bit A D)) (f : D → A) (i : Bool) :
    detects J Z o (differs f i) := by
  let P := fun s : Bit A D → Prop => ∃ a b, s (.inl a) ∧ s (.inr (i,b)) ∧ a ≠ f b
  obtain ⟨t,n,v⟩ := search_query Z J o P
    (fun _ _ h ⟨a,b,u,w,k⟩ => ⟨a,b,h _ u,h _ w,k⟩)
  exact ⟨t,n,fun X M x _ _ => v X M x⟩

theorem base_query [Fintype A] [Fintype D] [Fintype Q] (Z : Type)
    (o : List (Bit A D)) (B : Test J A Q) (q : Q) (b : Mode J Q) :
    detects J Z o (readsTrack Sum.inl B b q) :=
  track_query _ _ _ _ _ _ (fun _ h => h.1)

end SerialProof
end Index
