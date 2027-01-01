module
public import Mathlib.SetTheory.Cardinal.Order
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace Index

def Often (P : ℕ → Prop) := ∀ n, ∃ m, n ≤ m ∧ P m

def Peak (u : ℕ → ℕ) (c : ℕ) :=
  (∃ n, ∀ m ≥ n, u m ≤ c) ∧ Often (fun m => u m = c)

def EvenP (c : ℕ) : Bool := decide (c % 2 = 0)

def Good (b : Bool) (u : ℕ → ℕ) := ∃ c, Peak u c ∧ EvenP c = b

theorem peak_le {u : ℕ → ℕ} {k l : ℕ} (p : Peak u k) (q : Peak u l) : k ≤ l := by
  obtain ⟨n,h⟩ := q.1
  obtain ⟨m,r,e⟩ := p.2 n
  exact e ▸ h m r

theorem good_unique {u : ℕ → ℕ} {a b : Bool} (p : Good a u) (q : Good b u) : a = b := by
  obtain ⟨k,h,rfl⟩ := p
  obtain ⟨l,i,rfl⟩ := q
  rw [le_antisymm (peak_le h i) (peak_le i h)]

theorem good_tail {u : ℕ → ℕ} {b : Bool} (n : ℕ) :
    Good b (fun i => u (n+i)) ↔ Good b u := by
  constructor
  · rintro ⟨k,⟨⟨m,h⟩,r⟩,p⟩
    refine ⟨k,⟨⟨n+m,fun i hi => ?_⟩,fun i => ?_⟩,p⟩
    · simpa only [Nat.add_sub_of_le (by omega : n ≤ i)] using h (i-n) (by omega)
    · obtain ⟨j,hj,e⟩ := r i
      exact ⟨n+j,by omega,e⟩
  · rintro ⟨k,⟨⟨m,h⟩,r⟩,p⟩
    refine ⟨k,⟨⟨m,fun i hi => h (n+i) (by omega)⟩,fun i => ?_⟩,p⟩
    obtain ⟨j,hj,e⟩ := r (n+i)
    exact ⟨j-n,by omega,by change u (n+(j-n)) = k; rwa [Nat.add_sub_of_le (by omega : n ≤ j)]⟩

theorem parity_succ (k : ℕ) : EvenP (k+1) = !EvenP k := by
  apply Bool.eq_iff_iff.mpr
  simp [EvenP]
  omega

theorem chain {X : Type} (E : X → ℕ → X → Prop) (s : X)
    (h : ∀ x, ∃ k y, E x k y) :
    ∃ (p : ℕ → X) (c : ℕ → ℕ), p 0 = s ∧ ∀ i, E (p i) (c i) (p (i+1)) := by
  choose k y r using h
  let p : ℕ → X := Nat.rec s (fun _ => y)
  exact ⟨p,k ∘ p,rfl,fun i => r (p i)⟩

abbrev Val (X : Type) := ℕ → X → Prop

-- A round is a positive condition on the allowed coloured exits.
structure Arena (X : Type) where
  step : X → Val X → Prop
  mono : ∀ x P Q, (∀ k y, P k y → Q k y) → step x P → step x Q

variable {X : Type} {b : Bool} {G : Arena X} {x : X}

def Move (G : Arena X) (b : Bool) (x : X) (P : Val X) :=
  if b then G.step x P else ¬ G.step x (fun k y => ¬ P k y)

def Bounded (G : Arena X) (d : ℕ) :=
  ∀ x (P Q : Val X), (∀ k, k < d → ∀ y, P k y → Q k y) → G.step x P → G.step x Q

theorem move_mono {P Q : Val X} (h : ∀ k y, P k y → Q k y) :
    Move G b x P → Move G b x Q := by
  cases b
  · exact fun p q => p (G.mono x _ _ (fun k y z u => z (h k y u)) q)
  · exact G.mono x _ _ h

theorem bounded_move {d : ℕ} (hd : Bounded G d) {P Q : Val X}
    (h : ∀ k, k < d → ∀ y, P k y → Q k y) :
    Move G b x P → Move G b x Q := by
  cases b
  · exact fun p q => p (hd x _ _ (fun k l y z u => z (h k l y u)) q)
  · exact hd x _ _ h

theorem meet_move {P Q : Val X} (p : Move G b x P) (q : Move G (!b) x Q) :
    ∃ k y, P k y ∧ Q k y := by
  by_contra h
  cases b
  · exact p (G.mono x _ _ (fun k y t u => h ⟨k,y,u,t⟩) q)
  · exact q (G.mono x _ _ (fun k y t u => h ⟨k,y,t,u⟩) p)

structure Region (G : Arena X) (b : Bool) where
  dom : X → Prop
  edge : X → Val X
  play : ∀ x, dom x → Move G b x (edge x)
  stay : ∀ x k y, edge x k y → dom y
  parity : ∀ (p : ℕ → X) (c : ℕ → ℕ), (∀ i, edge (p i) (c i) (p (i+1))) → Good b c

def Win (G : Arena X) (b : Bool) (x : X) := ∃ R : Region G b, R.dom x

theorem excludes (a : Win G b x) (z : Win G (!b) x) : False := by
  obtain ⟨R,h⟩ := a
  obtain ⟨S,j⟩ := z
  let Y := {y // R.dom y ∧ S.dom y}
  let E : Y → ℕ → Y → Prop := fun u k v => R.edge u k v ∧ S.edge u k v
  have step : ∀ u, ∃ k v, E u k v := by
    intro u
    obtain ⟨k,y,r,s⟩ := meet_move (R.play u u.property.1) (S.play u u.property.2)
    exact ⟨k,⟨y,R.stay _ _ _ r,S.stay _ _ _ s⟩,r,s⟩
  obtain ⟨p,c,_,t⟩ := chain E ⟨x,h,j⟩ step
  have e := good_unique (R.parity (fun i => p i) c (fun i => (t i).1))
    (S.parity (fun i => p i) c (fun i => (t i).2))
  cases b <;> contradiction

-- Prioritize winning regions in a well-order. A play can switch to an
-- earlier region only finitely often.
theorem uniform (G : Arena X) (b : Bool) :
    ∃ R : Region G b, ∀ x, Win G b x → R.dom x := by
  classical
  obtain ⟨ord,wf⟩ := exists_wellFoundedLT (Region G b)
  let W := Win G b
  have pick : ∀ u : Subtype W, ∃ R : Region G b, R.dom u ∧ ∀ S : Region G b, S.dom u → ¬ S < R :=
    fun u => wellFounded_lt.has_min {R : Region G b | R.dom u} u.property
  choose f h using pick
  let E : X → Val X := fun u k v => ∃ a : W u, (f ⟨u,a⟩).edge u k v
  refine ⟨⟨W,E,?_,?_,?_⟩,fun _ hx => hx⟩
  · intro u a
    exact move_mono (fun _ _ e => ⟨a,e⟩) ((f ⟨u,a⟩).play u (h ⟨u,a⟩).1)
  · rintro u k v ⟨a,e⟩
    exact ⟨_,(f ⟨u,a⟩).stay _ _ _ e⟩
  · intro p c path
    choose a e using path
    let g := fun i => f ⟨p i,a i⟩
    have dec : ∀ i, g (i+1) ≤ g i :=
      fun i => le_of_not_gt ((h ⟨p (i+1),a (i+1)⟩).2 (g i) ((g i).stay _ _ _ (e i)))
    obtain ⟨R,⟨n,rfl⟩,m⟩ := wellFounded_lt.has_min (Set.range g) ⟨_,0,rfl⟩
    have fixed : ∀ i, g (n+i) = g n := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        exact le_antisymm ((dec (n+i)).trans ih.le) (le_of_not_gt (m _ ⟨_,rfl⟩))
    apply (good_tail n).mp
    apply (g n).parity (fun i => p (n+i))
    intro i
    rw [← fixed i]
    exact e (n+i)

def Cut (G : Arena X) (d : ℕ) (U : X → Prop) : Arena X where
  step u P := G.step u (fun k y => if k < d then P k y else U y)
  mono u P Q h := G.mono u _ _ (by intro k y; split; exact h k y; exact id)

theorem cut_bounded (G : Arena X) (d : ℕ) (U : X → Prop) : Bounded (Cut G d U) d := by
  intro u P Q h
  apply G.mono
  intro k y
  split
  · exact h k ‹_› y
  · exact id

def Outcome (b : Bool) (U : X → Prop) (y : X) := if b then U y else ¬ U y

theorem cut_move {U : X → Prop} {d : ℕ} {P : Val X} :
    Move (Cut G d U) b x P ↔
    Move G b x (fun k y => if k < d then P k y else Outcome b U y) := by
  cases b
  · simp only [Move,Cut,Outcome,Bool.false_eq_true,ite_false]
    have eq : (fun k y => if k < d then ¬ P k y else U y) =
        (fun k y => ¬ (if k < d then P k y else ¬ U y)) := by
      funext k y
      split <;> simp
    rw [eq]
  · rfl

theorem escape {d : ℕ} {U : X → Prop} (safe : ∀ y, Outcome b U y → Win G b y)
    (a : Win (Cut G d U) b x) : Win G b x := by
  classical
  obtain ⟨R,h⟩ := a
  obtain ⟨S,all⟩ := uniform G b
  let E : X → Val X := fun u k v => if S.dom u then S.edge u k v
    else if k < d then R.edge u k v else S.dom v
  refine ⟨⟨fun u => R.dom u ∨ S.dom u,E,?_,?_,?_⟩,Or.inl h⟩
  · intro u hu
    by_cases j : S.dom u
    · simpa only [E,ite_eq_left j] using S.play u j
    apply move_mono _ (cut_move.mp (R.play u (hu.resolve_right j)))
    intro k y
    simp only [E,ite_eq_right j]
    split
    · exact id
    · exact fun p => all _ (safe _ p)
  · intro u k v e
    unfold E at e
    split at e
    · exact Or.inr (S.stay _ _ _ e)
    · split at e
      · exact Or.inl (R.stay _ _ _ e)
      · exact Or.inr e
  · intro p c path
    by_cases hit : ∃ n, S.dom (p n)
    · obtain ⟨n,j⟩ := hit
      have tail : ∀ i, S.dom (p (n+i)) := by
        intro i
        induction i with
        | zero => exact j
        | succ i ih =>
          apply S.stay (p (n+i)) (c (n+i))
          simpa only [E,ite_eq_left ih,Nat.add_assoc] using path (n+i)
      apply (good_tail n).mp
      apply S.parity (fun i => p (n+i))
      intro i
      simpa only [E,ite_eq_left (tail i),Nat.add_assoc] using path (n+i)
    · apply R.parity p
      intro i
      have hn : ¬ S.dom (p i) := fun e => hit ⟨_,e⟩
      have z := path i
      simp only [E,ite_eq_right hn] at z
      split at z
      · exact z
      · exact False.elim (hit ⟨_,z⟩)

theorem resume {d : ℕ} {U : X → Prop} (cap : Bounded G (d+1)) (fav : EvenP d = b)
    (all : ∀ y, Outcome b U y → Win (Cut G d U) b y)
    (start : Outcome b U x) : Win G b x := by
  obtain ⟨R,a⟩ := uniform (Cut G d U) b
  let E : X → Val X := fun u k v => if k < d then R.edge u k v else k = d ∧ R.dom v
  refine ⟨⟨R.dom,E,?_,?_,?_⟩,a _ (all x start)⟩
  · intro u h
    apply bounded_move cap _ (cut_move.mp (R.play u h))
    intro k l v
    unfold E
    split
    · exact id
    · exact fun j => ⟨by omega,a _ (all v j)⟩
  · intro u k v e
    unfold E at e
    split at e
    · exact R.stay _ _ _ e
    · exact e.2
  · intro p c path
    by_cases h : Often (fun i => c i = d)
    · refine ⟨d,⟨⟨0,?_⟩,h⟩,fav⟩
      intro i _
      have e := path i
      unfold E at e
      split at e
      · omega
      · exact e.1.le
    · unfold Often at h
      push Not at h
      obtain ⟨n,h⟩ := h
      apply (good_tail n).mp
      apply R.parity (fun i => p (n+i))
      intro i
      have e := path (n+i)
      unfold E at e
      split at e
      · exact e
      · exact False.elim (h _ (by omega) e.1)

theorem determined {d : ℕ} (cap : Bounded G d) (x : X) : Win G true x ∨ Win G false x := by
  classical
  induction d generalizing G x with
  | zero =>
    by_cases h : G.step x (fun _ _ => False)
    · left
      refine ⟨⟨(· = x),fun _ _ _ => False,?_,fun _ _ _ e => e.elim,?_⟩,rfl⟩
      · rintro _ rfl; exact h
      · exact fun _ _ e => (e 0).elim
    · right
      refine ⟨⟨(· = x),fun _ _ _ => False,?_,fun _ _ _ e => e.elim,?_⟩,rfl⟩
      · rintro _ rfl
        exact fun u => h (cap _ _ _ (fun k l => False.elim (Nat.not_lt_zero k l)) u)
      · exact fun _ _ e => (e 0).elim
  | succ d ih =>
    let p := EvenP d
    let U := fun y => if p then ¬ Win G false y else Win G true y
    have safe : ∀ y, Outcome (!p) U y → Win G (!p) y := by
      intro y
      simp only [U,Outcome]
      cases p <;> simp
    have all : ∀ y, Outcome p U y → Win (Cut G d U) p y := by
      intro y hy
      have no : ¬ Win (Cut G d U) (!p) y := by
        intro r
        have e := escape safe r
        simp only [Outcome,U] at hy
        cases hp : p <;> simp [hp] at hy e <;> contradiction
      have t := ih (cut_bounded G d U) y
      cases hp : p <;> simp [hp] at no <;> tauto
    by_cases hx : Outcome p U x
    · have e := resume cap (show EvenP d = p from rfl) all hx
      cases hp : p <;> rw [hp] at e <;> tauto
    · have t : Outcome (!p) U x := by
        unfold Outcome at *
        cases hp : p <;> simp [hp] at hx ⊢ <;> assumption
      have e := safe _ t
      cases hp : p <;> simp [hp] at e <;> tauto

end Index
