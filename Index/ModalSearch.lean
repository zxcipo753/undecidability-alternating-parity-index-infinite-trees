module
public import Index.PromiseCheck
@[expose] public section
namespace Index

variable {J K : Band} {V A : Type}

def formulas (al : Listing A) (J : Band) : ℕ → {V : Type} → Listing V → List (Mu J Unit A V)
  | 0,_,_ => []
  | n+1,_,vars =>
    let l := formulas al J n vars
    let m := formulas al J n (listOption vars)
    (listBits al).states.map Mu.atom ++ vars.states.map Mu.var ++
    l.flatMap (fun p => l.flatMap (fun q => [.conj p q,.disj p q])) ++
    l.flatMap (fun p => [.dia () p,.box () p]) ++
    (List.finRange J.width).flatMap (fun c => m.map (Mu.bind c))

theorem formulas_cover (al : Listing A) (p : Mu J Unit A V) (vars : Listing V) :
    ∃ k, ∀ n ≥ k, p ∈ formulas al J n vars := by
  induction p with
  | atom f =>
    refine ⟨1,?_⟩
    rintro (_|n) h
    · omega
    · simp [formulas,(listBits al).all]
  | var v =>
    refine ⟨1,?_⟩
    rintro (_|n) h
    · omega
    · simp [formulas,vars.all]
  | conj p q i j | disj p q i j =>
    obtain ⟨a,s⟩ := i vars
    obtain ⟨b,t⟩ := j vars
    refine ⟨max a b + 1,?_⟩
    rintro (_|n) h
    · omega
    · have x := s n (by omega)
      have y := t n (by omega)
      simp [formulas,x,y]
  | dia d p i | box d p i =>
    obtain ⟨a,s⟩ := i vars
    refine ⟨a+1,?_⟩
    rintro (_|n) h
    · omega
    · cases d
      simp [formulas,s n (by omega)]
  | bind c p i =>
    obtain ⟨a,s⟩ := i (listOption vars)
    refine ⟨a+1,?_⟩
    rintro (_|n) h
    · omega
    · simp [formulas,s n (by omega)]

def freeDecision {V : Type} (p : Mu J Unit A V) (l : Listing V) (v : V) : Decidable (p.free v) :=
  match p with
  | .atom _ => isFalse id
  | .var w => l.eq w v
  | .conj p q | .disj p q => by
    letI := freeDecision p l v
    letI := freeDecision q l v
    exact inferInstanceAs (Decidable (p.free v ∨ q.free v))
  | .dia _ p | .box _ p => freeDecision p l v
  | .bind _ p => freeDecision p (listOption l) (some v)

def rankDecision {V : Type} (p : Mu J Unit A V) (l : Listing V) (r : V → Color J) :
    Decidable (p.ranked r) :=
  match p with
  | .atom _ | .var _ => isTrue trivial
  | .conj p q | .disj p q => by
    letI := rankDecision p l r
    letI := rankDecision q l r
    exact inferInstanceAs (Decidable (p.ranked r ∧ q.ranked r))
  | .dia _ p | .box _ p => rankDecision p l r
  | .bind c p => by
    letI := enumerated l
    letI : ∀ v, Decidable (p.free (some v)) := fun v => freeDecision p (listOption l) (some v)
    letI := rankDecision p (listOption l) (extendEnv r c)
    exact inferInstanceAs (Decidable ((∀ v, p.free (some v) → c ≤ r v) ∧
      p.ranked (extendEnv r c)))

def posDecision {V : Type} (p : Mu J Unit Bool V) : Decidable (p.positive (· ≤ ·)) :=
  match p with
  | .atom f => inferInstanceAs (Decidable (∀ a b : Bool, a ≤ b → f a = true → f b = true))
  | .var _ => isTrue trivial
  | .conj p q | .disj p q => by
    letI := posDecision p
    letI := posDecision q
    exact inferInstanceAs (Decidable (p.positive (· ≤ ·) ∧ q.positive (· ≤ ·)))
  | .dia _ p | .box _ p | .bind _ p => posDecision p

def modalSearch (al : Listing A) (binary : Bool) (p : Mu K Unit A Empty)
    (n : p.ranked Empty.elim) (J : Band) (extra : Mu J Unit A Empty → Bool) (k : ℕ) :=
  (formulas al J k listEmpty).any fun q =>
    letI := rankDecision q listEmpty Empty.elim
    if h : q.ranked Empty.elim then extra q && decideEquivalent al binary p q n h else false

theorem modal_search (al : Listing A) (binary finiteOnly : Bool) (p : Mu K Unit A Empty)
    (n : p.ranked Empty.elim) (J : Band) (extra : Mu J Unit A Empty → Bool) :
    (∃ k, modalSearch al binary p n J extra k = true) ↔
      ∃ q : Mu J Unit A Empty, q.ranked Empty.elim ∧ extra q = true ∧
        FrameEquivalent binary finiteOnly p q := by
  simp only [modalSearch,List.any_eq_true]
  constructor
  · rintro ⟨k,q,_,test⟩
    split at test
    next h =>
      rw [Bool.and_eq_true,decides_equivalence al n h binary finiteOnly] at test
      exact ⟨q,h,test⟩
    next => contradiction
  · rintro ⟨q,h,v,e⟩
    obtain ⟨k,a⟩ := formulas_cover al q listEmpty
    refine ⟨k,q,a k le_rfl,?_⟩
    split
    · rw [Bool.and_eq_true]
      exact ⟨v,(decides_equivalence al n h binary finiteOnly).mpr e⟩
    next no => exact (no h).elim

theorem modal_index_search (al : Listing A) (binary finiteOnly : Bool) (p : Mu K Unit A Empty)
    (n : p.ranked Empty.elim) (J : Band) :
    (∃ k, modalSearch al binary p n J (fun _ => true) k = true) ↔
      ∃ q : Mu J Unit A Empty, q.ranked Empty.elim ∧ FrameEquivalent binary finiteOnly p q := by
  simpa using modal_search al binary finiteOnly p n J (fun _ => true)

def checkPositive (p : Mu J Unit Bool Empty) := @decide _ (posDecision p)

theorem modal_positive_search (binary finiteOnly : Bool) (p : Mu J Unit Bool Empty)
    (n : p.ranked Empty.elim) :
    (∃ k, modalSearch listBool binary p n J checkPositive k = true) ↔
      ∃ q : Mu J Unit Bool Empty, q.ranked Empty.elim ∧ q.positive (· ≤ ·) ∧
        FrameEquivalent binary finiteOnly p q := by
  simpa only [checkPositive,decide_eq_true_eq] using
    modal_search listBool binary finiteOnly p n J checkPositive

end Index
