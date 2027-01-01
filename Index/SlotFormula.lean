module
public import Index.SlotModels
public import Index.Masked
@[expose] public section
namespace Index

variable {I A V : Type} {J : Band}

def slotRead (p : Modal J A V) : ℕ → Modal J A V
  | 0 => .next false p
  | n+1 => .next true (slotRead p n)

theorem read_number (p : Modal J A V) (r : V → Color J) (n : ℕ) :
    numbered r (slotRead p n) ↔ numbered r p := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem read_uses (p : Modal J A V) (v : V) (n : ℕ) :
    uses (slotRead p n) v ↔ uses p v := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem read_walk (p : Modal J A V) (t : Tree A) (e : Env V) (n : ℕ) (u : Addr) :
    meaning t (slotRead p n) e u ↔
      meaning t p e (slotWalk (fun (w : Addr) d => d::w) n u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih => exact ih (true::u)

def slotChoice (l : Listing I) (b : Bool) (p : Modal J (SlotLetter I A) V) :=
  modalList b (fun i => twins (!b) (.test (fun a => decide (a.2 i = b)))
    (slotRead p (slotNumber l i))) l.states

theorem list_uses {f : I → Modal J A V} {b : Bool} {l : List I} {v : V}
    (h : uses (modalList b f l) v) : ∃ i, uses (f i) v := by
  induction l with
  | nil => exact False.elim h
  | cons i l ih =>
    obtain ⟨(_|_),a⟩ := h
    · exact ih a
    · exact ⟨i,a⟩

theorem choice_uses (l : Listing I) (b : Bool) (p : Modal J (SlotLetter I A) V) (v : V)
    (h : uses (slotChoice l b p) v) : uses p v := by
  obtain ⟨i,a⟩ := list_uses h
  obtain ⟨(_|_),t⟩ := a
  · exact False.elim t
  · exact (read_uses p v _).mp t

theorem choice_number (l : Listing I) (b : Bool) (p : Modal J (SlotLetter I A) V)
    (r : V → Color J) (h : numbered r p) : numbered r (slotChoice l b p) := by
  apply list_numbered
  rintro i (_|_)
  · trivial
  · exact (read_number _ _ _).mpr h

theorem slot_semantics (l : Listing I) (b : Bool) (p : Modal J (SlotLetter I A) V)
    (t : Tree (SlotLetter I A)) (e : Env V) (u : Addr) :
    meaning t (slotChoice l b p) e u ↔ see b (slotTree l t) u (meaning t p e) := by
  cases b
  · rw [slotChoice,modal_all]
    constructor
    · rintro h _ ⟨i,z,rfl⟩
      have a := (twins_or _ _ _ _ _).mp (h i (l.all i))
      apply (read_walk _ _ _ _ _).mp
      exact a.resolve_left (by change ¬ decide ((t u).2 i = false) = true; simp [z])
    · intro h i _
      apply (twins_or _ _ _ _ _).mpr
      cases z : (t u).2 i
      · exact Or.inl (decide_eq_true z)
      · exact Or.inr ((read_walk _ _ _ _ _).mpr (h _ ⟨i,z,rfl⟩))
  · rw [slotChoice,modal_some]
    constructor
    · rintro ⟨i,_,h⟩
      obtain ⟨z,p'⟩ := (twins_and _ _ _ _ _).mp h
      exact ⟨_,⟨i,of_decide_eq_true z,rfl⟩,(read_walk _ _ _ _ _).mp p'⟩
    · rintro ⟨_,⟨i,z,rfl⟩,h⟩
      exact ⟨i,l.all i,(twins_and _ _ _ _ _).mpr ⟨decide_eq_true z,
        (read_walk _ _ _ _ _).mpr h⟩⟩

def slotsFormula (l : Listing I) : {V : Type} → Mu J Unit A V → Modal J (SlotLetter I A) V
  | _, .atom f => .test (fun a => f a.1)
  | _, .var v => .ref v
  | _, .conj p q => twins false (slotsFormula l p) (slotsFormula l q)
  | _, .disj p q => twins true (slotsFormula l p) (slotsFormula l q)
  | _, .dia _ p => slotChoice l true (slotsFormula l p)
  | _, .box _ p => slotChoice l false (slotsFormula l p)
  | _, .bind c p => .bind c (slotsFormula l p)

theorem slots_uses (l : Listing I) (p : Mu J Unit A V) (v : V) :
    uses (slotsFormula l p) v → p.free v := by
  induction p with
  | atom | var => exact id
  | conj p q i j | disj p q i j =>
    rintro ⟨(_|_),h⟩
    · exact Or.inl (i v h)
    · exact Or.inr (j v h)
  | dia _ p i => exact fun h => i v (choice_uses l true _ _ h)
  | box _ p i => exact fun h => i v (choice_uses l false _ _ h)
  | bind c p i => exact i (some v)

theorem slots_rank (l : Listing I) (p : Mu J Unit A V) (r : V → Color J) :
    p.ranked r → numbered r (slotsFormula l p) := by
  induction p with
  | atom | var => exact id
  | conj p q i j | disj p q i j =>
    rintro h (_|_)
    · exact i r h.1
    · exact j r h.2
  | dia _ p i => exact fun h => choice_number l true _ _ (i r h)
  | box _ p i => exact fun h => choice_number l false _ _ (i r h)
  | bind c p i => exact fun h => ⟨fun v u => h.1 v (slots_uses l p _ u),i _ h.2⟩

theorem slots_meaning (l : Listing I) (p : Mu J Unit A V) (t : Tree (SlotLetter I A)) (e : Env V) :
    meaning t (slotsFormula l p) e = interp (slotTree l t) p e := by
  induction p with
  | atom | var => rfl
  | bind c p i =>
    change fixed (EvenP (color J c)) (bindBody (meaning t (slotsFormula l p)) e) =
      fixed _ (bindBody (interp (slotTree l t) p) e)
    exact bind_congr _ (fun w => i (extendEnv e w))
  | conj p q i j =>
    funext u
    apply propext
    rw [slotsFormula,twins_and,i,j]
    rfl
  | disj p q i j =>
    funext u
    apply propext
    rw [slotsFormula,twins_or,i,j]
    rfl
  | dia d p i | box d p i =>
    funext u
    apply propext
    rw [slotsFormula,slot_semantics,i]
    rfl

def slotPresentation (l : Listing I) (p : Mu J Unit A Empty) (n : p.ranked Empty.elim) :
    Presentation (fun t => interp (slotTree l t) p Empty.elim []) :=
  let a := compileModal (slotsFormula l p) Empty.elim (slots_rank l p _ n)
  ⟨J,a.State,a.listing,_,outputTable a,a.start,fun t =>
    (compiled_modal a t).trans (Iff.of_eq (congrFun (slots_meaning l p t Empty.elim) []))⟩

end Index
