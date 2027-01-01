module
public import Index.FiniteSyntax
@[expose] public section
namespace Index

variable {X : Type} {G : Arena X} {d : ℕ}

theorem winner_bit (cap : Bounded G d) (x : X) (p : Bool) (a : Bool)
    (h : a = true ↔ Win G true x) : a = p ↔ Win G p x := by
  cases p
  · rw [← Bool.not_eq_true,h]
    exact ⟨fun n => (determined cap x).resolve_left n,fun w v => excludes v w⟩
  · exact h

-- The player favoured by the largest colour may certify a set of
-- positions to which play can return on that colour.
theorem cut_certificate (cap : Bounded G (d+1)) (p : Bool) (hp : EvenP d = p) (x : X) :
    Win G p x ↔ ∃ u : X → Bool, u x = p ∧
      ∀ y, u y = p → Win (Cut G d (fun z => u z = true)) p y := by
  classical
  have out : ∀ (u : X → Bool) y b, Outcome b (fun z => u z = true) y ↔ u y = b := by
    intro u y b
    cases b <;> simp [Outcome]
  constructor
  · let u := fun y => decide (Win G true y)
    have key : ∀ y b, u y = b ↔ Win G b y :=
      fun y b => winner_bit cap y b (u y) decide_eq_true_iff
    refine fun w => ⟨u,(key x p).mpr w,fun y a => ?_⟩
    have safe : ∀ z, Outcome (!p) (fun i => u i = true) z → Win G (!p) z :=
      fun z t => (key z _).mp ((out u z _).mp t)
    have no := fun v => excludes ((key y p).mp a) (escape (d := d) safe v)
    have det := determined (cut_bounded G d (fun z => u z = true)) y
    cases p
    · exact det.resolve_left no
    · exact det.resolve_right no
  · rintro ⟨u,e,r⟩
    exact resume cap hp (fun y h => r y ((out u y p).mp h)) ((out u x p).mpr e)

abbrev StepBits (X : Type) := X → (ℕ → X → Bool) → Bool

def ReadsStep (G : Arena X) (s : StepBits X) :=
  ∀ x v, s x v = true ↔ G.step x (fun k y => v k y = true)

def cutBits (s : StepBits X) (d : ℕ) (u : X → Bool) : StepBits X :=
  fun x v => s x (fun k y => if k < d then v k y else u y)

theorem cut_bits {s : StepBits X} (r : ReadsStep G s) (d : ℕ) (u : X → Bool) :
    ReadsStep (Cut G d (fun y => u y = true)) (cutBits s d u) := by
  intro x v
  simp only [cutBits,Cut]
  rw [r x]
  apply iff_of_eq
  apply congrArg (G.step x)
  funext k y
  split <;> rfl

def solveArena [DecidableEq X] (st : Listing X) : ℕ → StepBits X → X → Bool
  | 0, s, x => s x (fun _ _ => false)
  | m+1, s, x =>
    let p := EvenP m
    let yes := (assignments st.states).any fun u =>
      (u x == p) && st.states.all (fun y =>
        if u y = p then solveArena st m (cutBits s m u) y == p else true)
    if yes then p else !p

theorem solve_arena [DecidableEq X] (st : Listing X) (cap : Bounded G d)
    {s : StepBits X} (r : ReadsStep G s) (x : X) :
    solveArena st d s x = true ↔ Win G true x := by
  induction d generalizing G s x with
  | zero =>
    rw [solveArena,r,one_step cap]
    exact ⟨G.mono _ _ _ (by simp),cap _ _ _ (by simp)⟩
  | succ d ih =>
    let p := EvenP d
    let f := fun u : X → Bool => (u x == p) && st.states.all (fun y =>
      if u y = p then solveArena st d (cutBits s d u) y == p else true)
    have test : ∀ u, f u = true ↔ u x = p ∧
        ∀ y, u y = p → Win (Cut G d (fun z => u z = true)) p y := by
      intro u
      simp only [f,Bool.and_eq_true,beq_iff_eq,List.all_eq_true]
      apply and_congr_right
      intro _
      have k := cut_bounded G d (fun z => u z = true)
      have spec := fun y => winner_bit k y p _ (ih k (cut_bits r d u) y)
      constructor
      · intro t y h
        have a := t y (st.all y)
        rw [ite_eq_left h,beq_iff_eq] at a
        exact (spec y).mp a
      · intro t y _
        split
        next h => exact beq_iff_eq.mpr ((spec y).mpr (t y h))
        next => rfl
    have yes : (assignments st.states).any f = true ↔ Win G p x := by
      rw [List.any_eq_true,cut_certificate cap p rfl]
      constructor
      · exact fun ⟨u,_,h⟩ => ⟨u,(test u).mp h⟩
      · rintro ⟨u,h⟩
        obtain ⟨v,m,e⟩ := assignments_cover st.states u
        have eq : v = u := funext (fun y => e y (st.all y))
        exact ⟨v,m,eq.symm ▸ (test u).mpr h⟩
    rw [solveArena]
    change (if (assignments st.states).any f then p else !p) = true ↔ _
    have finish : ∀ b a : Bool, (a = true ↔ Win G b x) →
        ((if a then b else !b) = true ↔ Win G true x) := by
      intro b a e
      cases b
      · simp only [Bool.not_false,ite_eq_right_iff,e]
        exact ⟨fun n => (determined cap x).resolve_right (fun w => Bool.false_ne_true (n w)),
          fun t h => (excludes t h).elim⟩
      · simpa using e
    exact finish p _ yes

end Index
