module
public import Index.Checks
@[expose] public section
namespace Index
open Mark
open scoped Classical
variable {J : Band}
abbrev Mode (J : Band) := Option (Color (up J))

inductive Flight (a : Pair J false) (x : ℕ) : Mode J → ℕ → Mode J → Prop where
  | wait : Flight a x none (color J a.low) none
  | check (k : Color (up J)) (q : Mode J) (src : q = none ∨ q = some k)
      (par : EvenP (level J k) = true) (le : x ≤ level J k) :
      Flight a x q (if x = level J k then color J a.high else color J a.low) (some k)

variable {a : Pair J false} {k : Color (up J)} {x c : ℕ} {q t : Mode J}

theorem flight_two (e : Flight a x q c t) :
    c = color J a.low ∨ c = color J a.high := by
  cases e with
  | wait => exact Or.inl rfl
  | check => split <;> simp

theorem flight_stays (e : Flight a x (some k) c t) :
    t = some k ∧ EvenP (level J k) = true ∧ x ≤ level J k ∧
    (c = color J a.high ↔ x = level J k) := by
  cases e with
  | check l _ s p le =>
    obtain rfl : k = l := Option.some.inj (s.resolve_left (by simp))
    simp [p,le,a.lt.ne]

theorem word_sound {u w : ℕ → ℕ} {p : ℕ → Mode J}
    (steps : ∀ i, Flight a (u i) (p i) (w i) (p (i+1)))
    (often : Often (fun i => w i = color J a.high)) : Good true u := by
  obtain ⟨m,_,hit⟩ := often 0
  have start : ∃ k, p (m+1) = some k := by
    have e := steps m
    generalize p m = z, p (m+1) = y, w m = l at e hit ⊢
    cases e with
    | wait => exact False.elim (a.lt.ne hit)
    | check => exact ⟨_,rfl⟩
  obtain ⟨k,s⟩ := start
  have fixed : ∀ i ≥ m+1, p i = some k := by
    intro i h
    induction i,h using Nat.le_induction with
    | base => exact s
    | succ i _ ih => exact (flight_stays (ih ▸ steps i : Flight a (u i) (some k) (w i) (p (i+1)))).1
  have info := fun i l => flight_stays (show Flight a (u i) (some k) (w i) (p (i+1)) by
    rw [← fixed i l]; exact steps i)
  refine ⟨level J k,⟨⟨m+1,fun i l => (info i l).2.2.1⟩,?_⟩,(info (m+1) le_rfl).2.1⟩
  intro i
  obtain ⟨j,r,h⟩ := often (max (m+1) i)
  exact ⟨j,by omega,(info j (by omega)).2.2.2.mp h⟩

def Normal (a : Pair J false) (x : ℕ) (q : Mode J) (P : Atom J (Mode J) → Prop) (i : Bool) :=
  ∃ c t, Flight a x q (color J c) t ∧ P (i,t,c)

def forecast (a : Pair J false) : Test J (Input J) (Mode J) where
  delta q s P :=
    let N := Normal a (level J s.1.2) q P
    if s.1.1 then ∃ i, N i else
      ∃ i, (s.2.H i ∧ N i) ∨ (s.2.R i ∧ N i ∧ P (!i,none,a.high))
  mono q s P S h := by
    have l : ∀ i, Normal a (level J s.1.2) q P i → Normal a (level J s.1.2) q S i :=
      fun _ ⟨c,t,e,z⟩ => ⟨c,t,e,h _ z⟩
    dsimp only
    split
    · exact fun ⟨i,e⟩ => ⟨i,l _ e⟩
    · rintro ⟨i,⟨u,e⟩|⟨u,e,v⟩⟩
      · exact ⟨i,Or.inl ⟨u,l _ e⟩⟩
      · exact ⟨i,Or.inr ⟨u,l _ e,h _ v⟩⟩

theorem forecast_positive (a : Pair J false) : Queries (forecast a) := by
  intro q s x y P h
  simp only [forecast]
  split
  · exact id
  · rintro ⟨i,⟨u,e⟩|⟨u,e,v⟩⟩
    · exact ⟨i,Or.inl ⟨h.2.1 _ u,e⟩⟩
    · exact ⟨i,Or.inr ⟨h.2.2 _ u,e,v⟩⟩

variable {g : Board (up J)} {f : Tree Mark} {r : Tree Flags}

def line (d : Tree Bool) (u : Addr) : ℕ → Addr :=
  Nat.rec u (fun _ v => d v :: v)

theorem line_eq (d : Tree Bool) (p : ℕ → Addr) (h : ∀ i, p (i+1) = d (p i)::p i)
    (m i : ℕ) : line d (p m) i = p (m+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change d (line d (p m) i)::line d (p m) i = p (m+i+1)
    rw [ih,h (m+i)]

def Ready (g : Board (up J)) (d : Tree Bool) (u : Addr) (k : Color (up J)) :=
  EvenP (level J k) = true ∧ (∀ i, priority g (line d u i) ≤ level J k) ∧
    Often (fun i => priority g (line d u i) = level J k)

def Safe (g : Board (up J)) (d : Tree Bool) (u : Addr) (q : Mode J) :=
  ∀ k, q = some k → Ready g d u k

theorem ready_next {d : Tree Bool} {u : Addr} (h : Ready g d u k) :
    Ready g d (d u::u) k := by
  have l : ∀ i, line d (d u::u) i = line d u (1+i) :=
    line_eq d (line d u) (fun _ => rfl) 1
  refine ⟨h.1,fun i => by rw [l]; exact h.2.1 _,?_⟩
  intro n
  obtain ⟨i,z,w⟩ := h.2.2 (1+n)
  exact ⟨i-1,by omega,by simpa only [l,Nat.add_sub_of_le (by omega : 1 ≤ i)] using w⟩

theorem dispatch (a : Pair J false) {d : Tree Bool} {u : Addr} (h : Safe g d u q) :
    ∃ c t, Flight a (priority g u) q (color J c) t ∧ Safe g d (d u::u) t ∧
      (t = none → ¬ ∃ k, Ready g d u k) := by
  by_cases act : ∃ k, (q = none ∨ q = some k) ∧ Ready g d u k
  · obtain ⟨k,e,p⟩ := act
    refine ⟨if priority g u = level J k then a.high else a.low,some k,?_,?_,by simp⟩
    · rw [apply_ite (color J)]
      exact .check k q e p.1 (p.2.1 0)
    · intro l eq
      cases eq
      exact ready_next p
  cases q with
  | some k => exact False.elim (act ⟨k,Or.inr rfl,h k rfl⟩)
  | none =>
    exact ⟨a.low,none,.wait,by simp [Safe],fun _ ⟨k,p⟩ => act ⟨k,Or.inl rfl,p⟩⟩

theorem predicted_high {d : Tree Bool} {p : ℕ → Addr} {s : ℕ → Mode J} {c : ℕ → ℕ}
    (path : ∀ i, p (i+1) = d (p i)::p i)
    (safe : ∀ i, Safe g d (p i) (s i))
    (step : ∀ i, Flight a (priority g (p i)) (s i) (c i) (s (i+1)))
    (wait : ∀ i, s (i+1) = none → ¬ ∃ k, Ready g d (p i) k)
    (ev : Good true (fun i => priority g (p i))) : Often (fun i => c i = color J a.high) := by
  obtain ⟨x,⟨⟨m,bd⟩,hit⟩,even⟩ := ev
  obtain ⟨j,_,eq⟩ := hit m
  let k := (g (p j)).2
  have ek : level J k = x := eq
  have ready : Ready g d (p m) k := by
    refine ⟨ek.symm ▸ even,fun i => ?_,?_⟩
    · rw [line_eq d p path,ek]; exact bd _ (by omega)
    · intro i
      obtain ⟨l,h,t⟩ := hit (m+i)
      refine ⟨l-m,by omega,?_⟩
      change priority g (line d (p m) (l-m)) = _
      rw [line_eq d p path,Nat.add_sub_of_le (by omega : m ≤ l),ek]
      exact t
  obtain ⟨y,hy⟩ : ∃ y, s (m+1) = some y := by
    cases h : s (m+1) with
    | some y => exact ⟨y,rfl⟩
    | none => exact False.elim (wait m h ⟨k,ready⟩)
  have fixed : ∀ i ≥ m+1, s i = some y := by
    intro i l
    induction i,l using Nat.le_induction with
    | base => exact hy
    | succ i _ ih =>
      have e := step i
      rw [ih] at e
      exact (flight_stays e).1
  intro n
  obtain ⟨i,l,h⟩ := (safe _ _ hy).2.2 n
  rw [line_eq d p path] at h
  have e := step (m+1+i)
  rw [fixed _ (by omega : m+1+i ≥ m+1)] at e
  exact ⟨_,by omega,(flight_stays e).2.2.2.mpr h⟩

end Index
