module
public import Index.Pumping
public import Index.Gap
@[expose] public section
namespace Index

-- The head stops at the left boundary on a left move from cell zero.
structure MachineRule (Q G : Type) where
  initial : Q
  zero : G
  rule : Q → G → Option (Q × G × Option Bool)

structure Config (Q G : Type) where
  control : Q
  head : ℕ
  tape : ℕ → G

variable {Q G : Type}

def initialConfig (M : MachineRule Q G) : Config Q G :=
  ⟨M.initial,0,fun _ => M.zero⟩

def moveHead (n : ℕ) : Option Bool → ℕ
  | none => n
  | some false => n-1
  | some true => n+1

def stepConfig (M : MachineRule Q G) (c : Config Q G) : Option (Config Q G) :=
  (M.rule c.control (c.tape c.head)).map (fun z =>
    ⟨z.1,moveHead c.head z.2.2,fun i => if i = c.head then z.2.1 else c.tape i⟩)

def computation (M : MachineRule Q G) : ℕ → Option (Config Q G) :=
  Nat.rec (some (initialConfig M)) (fun _ c => c.bind (stepConfig M))

def Halts (M : MachineRule Q G) := ∃ n, computation M n = none

theorem infinite_run {M : MachineRule Q G} (h : ¬ Halts M) :
    ∃ c : ℕ → Config Q G, c 0 = initialConfig M ∧ (∀ i, stepConfig M (c i) = some (c (i+1))) ∧
      ∀ i, (c i).head ≤ i := by
  have a : ∀ i, ∃ x, computation M i = some x := by
    intro i
    cases e : computation M i with
    | none => exact False.elim (h ⟨i,e⟩)
    | some x => exact ⟨x,rfl⟩
  choose c e using a
  have z : c 0 = initialConfig M := Option.some.inj (e 0).symm
  have s : ∀ i, stepConfig M (c i) = some (c (i+1)) := by
    intro i
    have p := e (i+1)
    change (computation M i).bind (stepConfig M) = _ at p
    rw [e i] at p
    exact p
  refine ⟨c,z,s,?_⟩
  intro i
  induction i with
  | zero => rw [z]; exact le_rfl
  | succ i ih =>
    have m := s i
    unfold stepConfig at m
    cases t : M.rule (c i).control ((c i).tape (c i).head) with
    | none => rw [t] at m; contradiction
    | some x =>
      rw [t] at m
      rw [← Option.some.inj m]
      change moveHead (c i).head x.2.2 ≤ _
      rcases x.2.2 with _|(_|_) <;> simp [moveHead] <;> omega

-- Disjoint tags for tape cells, mode, separators and counter digits.
abbrev Glyph (Q G : Type) := (G × Option Q) ⊕ (Bool ⊕ Option (Option Bool))
abbrev Text (Q G : Type) := List (Glyph Q G)
def separatorGlyph : Glyph Q G := .inr (.inr none)
def mark : Glyph Q G := .inr (.inr (some none))
def digit (b : Bool) : Glyph Q G := .inr (.inr (some (some b)))

def firstField (c : Config Q G) (l : ℕ) (checking : Bool) : Text Q G :=
  [.inr (.inl checking)] ++ (List.range l).map (fun i =>
    .inl (c.tape i,if i = c.head then some c.control else none)) ++ [separatorGlyph]

def restField (a j b : ℕ) : Text Q G :=
  List.replicate a (digit false) ++ [separatorGlyph] ++ List.replicate j (digit true) ++ List.replicate b (digit false)

def plain (c : Config Q G) (l i a j b : ℕ) :=
  field (firstField c l false) (digit true) i (restField a j b)

def testing (c : Config Q G) (l i a j b p q : ℕ) : Text Q G :=
  firstField c l true ++ List.replicate p mark ++ List.replicate (i-p) (digit true) ++
    List.replicate a (digit false) ++ [separatorGlyph] ++ List.replicate q mark ++
    List.replicate (j-q) (digit true) ++ List.replicate b (digit false)

def Room (c : Config Q G) (l i a j b : ℕ) :=
  c.head < l ∧ 0 < i+a ∧ 0 < j+b

inductive Vertex : Text Q G → Prop where
  | ordinary (c : Config Q G) (l i a j b : ℕ) (h : Room c l i a j b) :
      Vertex (plain c l i a j b)
  | check (c : Config Q G) (l i a j b p q : ℕ) (h : Room c l i a j b) (u : p ≤ i) (v : q ≤ j) :
      Vertex (testing c l i a j b p q)

def Starts (M : MachineRule Q G) (x : Text Q G) :=
  ∃ l a b, Room (initialConfig M) l 0 a 0 b ∧ x = plain (initialConfig M) l 0 a 0 b

def Errors (x : Text Q G) :=
  ∃ c l i a j b p q, Room c l i a j b ∧ ((p = i ∧ q < j) ∨ (p < i ∧ q = j)) ∧
    x = testing c l i a j b p q

inductive Forward (M : MachineRule Q G) : Text Q G → Text Q G → Prop where
  | run (c d : Config Q G) (l i a j b : ℕ) (step : stepConfig M c = some d)
      (src : c.head < l) (dst : d.head < l) :
      Forward M (plain c l i (a+1) j (b+1)) (plain d l (i+1) a (j+1) b)
  | enter (c : Config Q G) (l i a j b : ℕ) (h : Room c l i a j b) :
      Forward M (plain c l i a j b) (testing c l i a j b 0 0)
  | tick (c : Config Q G) (l i a j b p q : ℕ) (h : Room c l i a j b) (u : p < i) (v : q < j) :
      Forward M (testing c l i a j b p q) (testing c l i a j b (p+1) (q+1))

def Edge (M : MachineRule Q G) (x y : Text Q G) := Forward M x y ∨ Forward M y x

theorem forward_length {M : MachineRule Q G} {x y : Text Q G} (e : Forward M x y) :
    x.length = y.length := by
  cases e <;> simp [plain,testing,firstField,field,restField] <;> omega

theorem edge_length (M : MachineRule Q G) (x y : Text Q G) (e : Edge M x y) :
    x.length = y.length := e.elim forward_length (fun p => (forward_length p).symm)

theorem error_vertex (x : Text Q G) (h : Errors x) : Vertex x := by
  obtain ⟨c,l,i,a,j,b,p,q,m,t,rfl⟩ := h
  exact .check _ _ _ _ _ _ _ _ m (by omega) (by omega)

theorem start_vertex (M : MachineRule Q G) (x : Text Q G) (h : Starts M x) : Vertex x := by
  obtain ⟨l,a,b,m,rfl⟩ := h
  exact .ordinary _ _ _ _ _ _ m

theorem dead_stays {M : MachineRule Q G} {i n : ℕ}
    (dead : computation M i = none) (le : i ≤ n) : computation M n = none := by
  induction le with
  | refl => exact dead
  | step _ ih =>
    change (computation M _).bind (stepConfig M) = none
    rw [ih]
    rfl

theorem finite_witness {M : MachineRule Q G} {n : ℕ} (live : computation M n ≠ none) :
    PrefixWitness Vertex (Starts M) Errors (Edge M) n := by
  let c := fun i => (computation M i).getD (initialConfig M)
  have e : ∀ i ≤ n, computation M i = some (c i) := by
    intro i le
    unfold c
    cases eq : computation M i with
    | none => exact False.elim (live (dead_stays eq le))
    | some => rfl
  have z : c 0 = initialConfig M := rfl
  have step : ∀ i < n, stepConfig M (c i) = some (c (i+1)) := by
    intro i lt
    have h := e (i+1) lt
    change (computation M i).bind (stepConfig M) = _ at h
    rw [e i lt.le] at h
    exact h
  have head : ∀ i ≤ n, (c i).head ≤ i := by
    intro i
    induction i with
    | zero => exact fun _ => le_rfl
    | succ i ih =>
      intro p
      have a := ih (by omega)
      have m := step i p
      unfold stepConfig at m
      cases t : M.rule (c i).control ((c i).tape (c i).head) with
      | none => rw [t] at m; contradiction
      | some x =>
        rw [t] at m
        rw [← Option.some.inj m]
        change moveHead (c i).head x.2.2 ≤ _
        rcases x.2.2 with _|(_|_) <;> simp [moveHead] <;> omega
  let l := n+1
  let x := fun i => plain (c i) l i (l-i) i (l-i)
  have room : ∀ i ≤ n, Room (c i) l i (l-i) i (l-i) := by
    intro i e
    have := head i e
    unfold Room l
    omega
  have valid : ∀ i ≤ n, Vertex (x i) :=
    fun i e => .ordinary _ _ _ _ _ _ (room i e)
  have reach : ∀ i ≤ n, Relation.ReflTransGen (Link Vertex (Edge M)) (x 0) (x i) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl
    | succ i ih =>
      intro b
      refine .tail (ih (by omega)) ⟨valid _ (by omega),valid _ b,Or.inl ?_⟩
      unfold x
      rw [show l-i = l-(i+1)+1 by unfold l; omega]
      exact .run _ _ _ _ _ _ _ (step i b) (room _ (by omega)).1 (room _ b).1
  refine ⟨firstField (c n) l false,restField (l-n) n (l-n),digit true,x 0,?_,reach n le_rfl,?_⟩
  · exact ⟨l,l-0,l-0,by rw [← z]; exact room 0 (by omega),by unfold x; rw [z]⟩
  · intro m hm
    have r : Room (c n) l m (l-n) n (l-n) := by
      have := head n le_rfl
      unfold Room l
      omega
    let t := fun p => testing (c n) l m (l-n) n (l-n) p p
    have v : ∀ p ≤ m, Vertex (t p) := fun p e => .check _ _ _ _ _ _ _ _ r e (by omega)
    exact ⟨t,⟨.ordinary _ _ _ _ _ _ r,v 0 (by omega),Or.inl (.enter _ _ _ _ _ _ r)⟩,
      fun p e => ⟨v _ e.le,v _ e,Or.inl (.tick _ _ _ _ _ _ _ _ r e (by omega))⟩,
      ⟨_,_,_,_,_,_,m,m,r,Or.inl ⟨rfl,hm⟩,rfl⟩⟩



theorem tape_witness {M : MachineRule Q G} (infinite : ¬ Halts M) (n : ℕ) :
    PrefixWitness Vertex (Starts M) Errors (Edge M) n := by
  exact finite_witness (fun e => infinite ⟨n,e⟩)

variable [Fintype Q] [Fintype G] {J : Band}

def Domain (J : Band) (M : MachineRule Q G) := wordTree J (Legal Vertex (Edge M))
def Positives (J : Band) (M : MachineRule Q G) := wordTree J (Tagged (Starts M))
def Negatives (J : Band) (_M : MachineRule Q G) :=
  wordTree J (Tagged (Errors (Q := Q) (G := G)))

def forcedTerms (M : MachineRule Q G) (H : Headers J (Letter J)) (b : Bool)
    (t : Board J) :=
  ∃ x : Term J (Domain J M), Signed (Positives J M) (Negatives J M) b x ∧ render H x = t

theorem partition_implies_halts (M : MachineRule Q G)
    (h : Partition J (Domain J M) (Positives J M) (Negatives J M)) : Halts M := by
  by_contra n
  exact no_partition (edge_length M) error_vertex (tape_witness n) h

theorem separator_implies_halts (M : MachineRule Q G) (H : Headers J (Letter J))
    {L : Board J → Prop} (test : Recognizes J L)
    (h : Separates (forcedTerms M H true) (forcedTerms M H false) L) : Halts M := by
  obtain ⟨Y,fin,B,q,e⟩ := test
  by_contra n
  apply no_separator (edge_length M) error_vertex (start_vertex M) (tape_witness n) H B q
  intro x b s
  rw [e]
  cases b
  · exact iff_of_false (h.2 _ ⟨x,s,rfl⟩) Bool.false_ne_true
  · exact iff_of_true (h.1 _ ⟨x,s,rfl⟩) rfl

theorem cover_implies_halts (M : MachineRule Q G) (H : Headers J (Letter J))
    {U : Board J → Prop} (h : Feasible J U (forcedTerms M H)) : Halts M := by
  obtain ⟨Y,tests,_,z⟩ := h
  exact separator_implies_halts M H (tests true)
    ⟨fun x m => (z true x m).1,fun x m => (z false x m).2⟩

theorem total_implies_halts [Nonempty (Letter J)] (M : MachineRule Q G) (H : Headers J (Letter J))
    {U : Board J → Prop} (test : Recognizes J U)
    (sub : ∀ i x, forcedTerms M H i x → U x)
    (dis : ∀ x, forcedTerms M H false x → ¬ forcedTerms M H true x)
    {D : Type} [Fintype D] (C : Certificates (Letter J) D (forcedTerms M H))
    (yes : Recognizes J (fun t : Tree Bool => total (J := J) (decoder U C) (binary (Letter J) t))) :
    Halts M :=
  cover_implies_halts M H (extract_cover C sub dis test ((binary_iff _ _).mp yes))

end Index
