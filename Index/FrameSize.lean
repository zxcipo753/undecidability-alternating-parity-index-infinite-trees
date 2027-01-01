module
public import Index.FormulaFold
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

def boost (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => (boost s k + boost s k + s + 5) * (s+1) + 1

theorem boost_rec : Primrec₂ boost := by
  have h : Primrec₂ (fun (s : ℕ) (z : ℕ × ℕ) => (z.2+z.2+s+5)*(s+1)+1) := by
    unfold Primrec₂
    program
  apply (Primrec.nat_rec (.const 1) h).of_eq
  intro s k
  induction k with
  | zero => rfl
  | succ k ih => simp only [boost]; rw [← ih]

theorem boost_step (s k : ℕ) : boost s k + boost s k + 1 ≤ boost s (k+1) := by
  rw [boost,Nat.mul_succ]
  omega

theorem boost_mono (s : ℕ) : Monotone (boost s) := by
  apply monotone_nat_of_le_succ
  intro k
  have := boost_step s k
  omega

theorem mass_read (p : Modal J A V) (n : ℕ) : mass (slotRead p n) = mass p + n + 1 := by
  induction n with
  | zero => rfl
  | succ n i => rw [slotRead,mass,i]; omega

theorem mass_twins (b : Bool) (p q : Modal J A V) : mass (twins b p q) = mass p + mass q + 1 := rfl

theorem mass_choice (l : Listing I) (b : Bool) (p : Modal J (SlotLetter I A) V)
    (s k : ℕ) (a : l.states.length ≤ s) (h : mass p ≤ boost s k) :
    mass (slotChoice l b p) ≤ boost s (k+1) := by
  let f := fun i => twins (!b) (.test (fun w : SlotLetter I A => decide (w.2 i = b)))
    (slotRead p (slotNumber l i))
  let w := boost s k + boost s k + s + 5
  have aux (u : List I) : mass (modalList b f u) ≤ w*u.length + 1 := by
    induction u with
    | nil => simp [modalList,mass]
    | cons i u ih =>
      have ni : slotNumber l i < s := lt_of_lt_of_le
        (by let _ := l.eq; exact List.idxOf_lt_length_of_mem (l.all i)) a
      change mass (modalList b f u) + mass (f i) + 1 ≤ w*(u.length+1)+1
      rw [Nat.mul_succ]
      unfold f at *
      rw [mass_twins,mass,mass_read]
      unfold w at *
      omega
  rw [boost]
  exact (aux l.states).trans (Nat.add_le_add_right (Nat.mul_le_mul_left w (by omega)) _)

theorem mass_bound (l : Listing I) (s : ℕ) (a : l.states.length ≤ s) (al : Listing A)
    (p : Mu J Unit A V) (e : V → ℕ) :
    mass (slotsFormula l p) ≤ boost s (fold al cost e p) := by
  induction p with
  | atom | var => exact boost_mono s (Nat.zero_le 1)
  | conj p q i j | disj p q i j =>
    let x := fold al cost e p
    let y := fold al cost e q
    have b := (i e).trans (boost_mono s (Nat.le_add_right x y))
    have c := (j e).trans (boost_mono s (Nat.le_add_left y x))
    rw [slotsFormula,mass_twins,fold]
    exact (Nat.add_le_add_right (Nat.add_le_add b c) _).trans (boost_step s (x+y))
  | dia _ p i | box _ p i => exact mass_choice l _ _ s _ a (i e)
  | bind z p i => exact i _

def ceilingSize (u v : ℕ) :=
  let s := u+v+2
  boost s u + boost s v + 1

theorem ceiling_rec : Primrec₂ ceilingSize := by
  unfold Primrec₂ ceilingSize
  dsimp only
  program
  all_goals exact boost_rec.comp (by program) (by program)

theorem count_bound_list (s : Listing I) : count s ≤ s.states.length := by
  let _ := enumerated s
  rw [count_eq,← Fintype.card_fin s.states.length]
  apply Fintype.card_le_of_injective (stateNumber s)
  intro x y h
  exact (state_number s x).symm.trans ((congrArg (fun i => s.states.get i) h).trans
    (state_number s y))

theorem small_failure (binary fin : Bool) (al : Listing A)
    (p : Mu J Unit A Empty) (q : Mu K Unit A Empty)
    (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim)
    (no : ¬ FrameImplies binary fin p q) :
    ∃ r ≤ ceilingSize (fold al cost Empty.elim p) (fold al cost Empty.elim q),
      ∃ (M : Frame Unit A (Fin (witnessSize r (unionBand J (up K)).width))), ∃ x,
        (binary = true → degreeTwo M) ∧ interp M p Empty.elim x ∧ ¬ interp M q Empty.elim x := by
  let l := (frameSlots binary p q np nq).2
  let u := fold al cost Empty.elim p
  let v := fold al cost Empty.elim q
  have a : l.states.length ≤ u+v+2 := by
    unfold l frameSlots u v
    cases binary
    · change (listSum (controlList p np) (controlList q nq)).states.length ≤ _
      simp only [listSum,controlList,List.length_append,List.length_map]
      rw [← controls al p Empty.elim Empty.elim np,← controls al q Empty.elim Empty.elim nq]
      exact Nat.le_add_right _ _
    · change 2 ≤ _; omega
  let z := conjoin (slotPresentation l p np) (negatePresentation (slotPresentation l q nq))
  have sz : count z.states ≤ ceilingSize u v := by
    let f := slotPresentation l p np
    let g := slotPresentation l q nq
    let _ := enumerated f.states
    let _ := enumerated g.states
    have eq : count z.states = count f.states + count g.states + 1 := by
      change count (listOption (listSum f.states g.states)) = _
      simp only [count_eq,Fintype.card_option,Fintype.card_sum]
    rw [eq]
    unfold f g slotPresentation
    simp only [compile_size]
    exact Nat.add_le_add_right (Nat.add_le_add (mass_bound l _ a al p Empty.elim)
      (mass_bound l _ a al q Empty.elim)) _
  have bad : ¬ SlotImplies l p q := mt (frame_implication np nq binary fin).mp no
  unfold SlotImplies at bad
  push Not at bad
  obtain ⟨t,⟨x,f,b,rfl⟩,y,n⟩ := bounded_tree z bad
  have h := slot_fold l x f b
  refine ⟨_,sz,slotGraph l f b,x,?_,(bisim_closed h p (x := []) (y := x) rfl).mp y,
    fun w => n ((bisim_closed h q (x := []) (y := x) rfl).mpr w)⟩
  rintro rfl
  exact (slots_two _).mp (graph_slots _ _ _)

end SyntaxCode
end Index
