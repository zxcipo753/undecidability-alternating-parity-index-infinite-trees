module
public import Index.Prediction
@[expose] public section
namespace Index
open scoped Classical
open Mark

structure Pair (J : Band) (b : Bool) where
  low : Color J
  high : Color J
  lt : color J low < color J high
  sign : EvenP (color J low) = b

variable {J : Band} {b : Bool}

theorem high_sign (a : Pair J b) (adj : color J a.high = color J a.low+1) :
    EvenP (color J a.high) = !b := by rw [adj,parity_succ,a.sign]

theorem adjacent_pair (h : 3 ≤ J.width) (b : Bool) :
    ∃ a : Pair J b, color J a.high = color J a.low+1 := by
  by_cases a : EvenP J.lo = b
  · exact ⟨⟨base J,⟨1,by omega⟩,Nat.lt_succ_self _,a⟩,rfl⟩
  · have e : EvenP (J.lo+1) = b := by
      rw [parity_succ]
      revert a
      cases EvenP J.lo <;> cases b <;> decide
    exact ⟨⟨⟨1,by omega⟩,⟨2,by omega⟩,Nat.lt_succ_self _,e⟩,rfl⟩

theorem high_often {c : ℕ → ℕ} (a : Pair J b)
    (adj : color J a.high = color J a.low+1)
    (two : ∀ i, c i = color J a.low ∨ c i = color J a.high) :
    Good (!b) c ↔ Often (fun i => c i = color J a.high) := by
  constructor
  · intro h
    by_contra no
    unfold Often at no
    push Not at no
    obtain ⟨n,t⟩ := no
    have low : ∀ i ≥ n, c i = color J a.low := fun i l => (two i).resolve_right (t i l)
    have t' : Good b c := ⟨_,⟨⟨n,fun i l => (low i l).le⟩,
      fun i => ⟨max n i,le_max_right _ _,low _ (le_max_left _ _)⟩⟩,a.sign⟩
    have := good_unique h t'
    cases b <;> contradiction
  · intro h
    exact ⟨_,⟨⟨0,fun i _ => (two i).elim (fun e => e.le.trans a.lt.le) Eq.le⟩,h⟩,high_sign a adj⟩

structure Flags where
  C : Prop
  H : Bool → Prop
  R : Bool → Prop

def More (x y : Flags) := (x.C → y.C) ∧ (∀ i, x.H i → y.H i) ∧ ∀ i, x.R i → y.R i
abbrev Input (J : Band) := Letter (up J) × Flags
def Queries {Q : Type} (B : Test J (Input J) Q) :=
  ∀ q a x y P, More x y → B.delta q (a,x) P → B.delta q (a,y) P

def Table (f : Mark) (r : Flags) :=
  (r.C ↔ f ≠ free) ∧ (∀ i, r.H i ↔ f = force i) ∧
    match f with
    | free => ∃ i, r.R i
    | stop => ∀ i, ¬ r.R i
    | force i => ∀ j, r.R j ↔ j = i

def Valid (g : Board (up J)) (f : Tree Mark) (r : Tree Flags) :=
  ∀ u, (g u).1 = false → Table (f u) (r u)

def readFlags (g : Board (up J)) (r : Tree Flags) : Tree (Input J) := fun u => (g u,r u)

def priority (g : Board (up J)) (u : Addr) := color (up J) (g u).2

-- A challenger may pick any cutoff and odd ceiling. Every phase change
-- gives the higher odd output, and skipping a change is always permitted.
abbrev Phase (J : Band) := Option (Color (up J) × Bool)

def level (J : Band) (k : Color (up J)) := color (up J) k

def Event (J : Band) (s : Input J) (k : Color (up J)) (p : Bool) :=
  if p then level J s.1.2 = level J k else s.1.1 = false ∧ ¬ s.2.C

inductive Challenge (a : Pair J true) (s : Input J) : Phase J → Color J → Phase J → Prop where
  | wait : Challenge a s none a.low none
  | start (k : Color (up J)) (o : EvenP (level J k) = false) :
      Challenge a s none a.low (some (k,false))
  | skip (k : Color (up J)) (p : Bool) (le : level J s.1.2 ≤ level J k) :
      Challenge a s (some (k,p)) a.low (some (k,p))
  | take (k : Color (up J)) (p : Bool) (le : level J s.1.2 ≤ level J k)
      (hit : Event J s k p) : Challenge a s (some (k,p)) a.high (some (k,!p))

def guardTest (a : Pair J true) : Test J (Input J) (Phase J) where
  delta q s P := ∀ i c t, Challenge a s q c t → P (i,t,c)
  mono _ _ _ _ m h i c t e := m _ (h i c t e)

theorem guard_positive (a : Pair J true) : Queries (guardTest a) := by
  intro q s x y P h z i c t e
  apply z i c t
  cases e with
  | wait => exact .wait
  | start k o => exact .start k o
  | skip k p le => exact .skip k p le
  | take k p le hit =>
    apply Challenge.take (s := (s,x)) k p le
    cases p
    · exact ⟨hit.1,fun u => hit.2 (h.1 u)⟩
    · exact hit

theorem toggle_hits {p : ℕ → Bool} (tog : Often (fun i => p (i+1) ≠ p i)) (v : Bool) :
    Often (fun i => p (i+1) ≠ p i ∧ p i = v) := by
  intro n
  by_contra bad
  obtain ⟨j,l,e⟩ := tog n
  have eq : p (j+1) = v := by
    have h : p j ≠ v := fun t => bad ⟨j,l,e,t⟩
    revert h e
    cases p j <;> cases p (j+1) <;> cases v <;> decide
  have fixed : ∀ i ≥ j+1, p i = v := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact eq
    | succ i t ih =>
      by_contra z
      exact bad ⟨i,by omega,fun m => z (m.trans ih),ih⟩
  obtain ⟨i,r,h⟩ := tog (j+1)
  exact h ((fixed _ (by omega)).trans (fixed i r).symm)

variable {g : Board (up J)} {f : Tree Mark} {r : Tree Flags} {a : Pair J true}

theorem event_free (v : Valid g f r) (u : Addr) (k : Color (up J)) :
    Event J (readFlags g r u) k false ↔ IsFree g f u := by
  change ((g u).1 = false ∧ ¬ (r u).C) ↔ _
  by_cases e : (g u).1 = false
  · simp [IsFree,e,(v _ e).1]
  · simp [IsFree,e]

def AllChallenges (a : Pair J true) (t : Tree (Input J)) :=
  ∀ (p : ℕ → Addr) (q : ℕ → Phase J) (c : ℕ → Color J), Branch p → q 0 = none →
    (∀ i, Challenge a (t (p i)) (q i) (c i) (q (i+1))) → Good true (fun i => color J (c i))

theorem guard_exact (t : Tree (Input J)) : Accept (guardTest a) none t ↔ AllChallenges a t := by
  constructor
  · rintro ⟨R,h⟩ p q c path s checks
    have next : ∀ i, R.dom (p i,q i) →
        R.edge (p i,q i) (color J (c i)) (p (i+1),q (i+1)) := by
      intro i e
      obtain ⟨d,l⟩ := path.2 i
      rw [l]
      exact R.play _ e d _ _ (checks i)
    have dom : ∀ i, R.dom (p i,q i) := by
      intro i
      induction i with
      | zero => rw [path.1,s]; exact h
      | succ i ih => exact R.stay _ _ _ (next i ih)
    exact R.parity (fun i => (p i,q i)) _ (fun i => next i (dom i))
  · intro h
    rcases determined (run_bound (guardTest a) t) ([],none) with win|⟨R,j⟩
    · exact win
    let X := {z // R.dom z}
    let E := fun (x : X) k (y : X) => R.edge x k y ∧
      ∃ d c, y.val.1 = d::x.val.1 ∧ k = color J c ∧ Challenge a (t x.val.1) x.val.2 c y.val.2
    have step : ∀ x, ∃ k y, E x k y := by
      intro x
      by_contra bad
      apply R.play _ x.property
      intro d c z e m
      exact bad ⟨_,⟨_,R.stay _ _ _ m⟩,m,d,c,rfl,rfl,e⟩
    obtain ⟨p,c,l,path⟩ := chain E ⟨_,j⟩ step
    choose d k e using fun i => (path i).2
    have good := h (fun i => (p i).val.1) (fun i => (p i).val.2) k
      ⟨by simp [l],fun i => ⟨_,(e i).1⟩⟩ (by simp [l]) (fun i => (e i).2.2)
    have eq : c = fun i => color J (k i) := funext (fun i => (e i).2.1)
    have lose := R.parity (fun i => (p i).val) c (fun i => (path i).1)
    rw [eq] at lose
    exact False.elim (Bool.false_ne_true (good_unique lose good))



theorem no_often {P : ℕ → Prop} (h : ¬ Often P) : ∃ n, ∀ i ≥ n, ¬ P i := by
  unfold Often at h
  push Not at h
  exact h

theorem peak_exists {c : ℕ → ℕ} {d : ℕ} (bd : ∀ i, c i ≤ d) : ∃ k, Peak c k := by
  suffices ∀ n, (∃ m, ∀ i ≥ m, c i ≤ n) → ∃ k, Peak c k from this d ⟨0,fun i _ => bd i⟩
  intro n
  induction n with
  | zero =>
    rintro ⟨m,h⟩
    exact ⟨0,⟨m,h⟩,fun i => ⟨max m i,le_max_right _ _,Nat.eq_zero_of_le_zero (h _ (le_max_left _ _))⟩⟩
  | succ n ih =>
    intro l
    by_cases a : Often (fun i => c i = n+1)
    · exact ⟨_,l,a⟩
    obtain ⟨m,w⟩ := no_often a
    obtain ⟨k,h⟩ := l
    apply ih
    refine ⟨max m k,fun i j => ?_⟩
    have := w i (by omega)
    have := h i (by omega)
    omega

theorem check_sound (v : Valid g f r)
    (h : PathCheck g f) : AllChallenges a (readFlags g r) := by
  intro p q c path init steps
  have two : ∀ i, color J (c i) = color J a.low ∨ color J (c i) = color J a.high := by
    intro i
    have e := steps i
    generalize q i = x, c i = y, q (i+1) = z at *
    cases e <;> simp
  by_cases many : Often (fun i => color J (c i) = color J a.high)
  · obtain ⟨t,_,hi⟩ := many 0
    have started : ∃ k b, q t = some (k,b) := by
      have e := steps t
      have lt := a.lt
      generalize q t = x, c t = y, q (t+1) = z at *
      cases e <;> first | exact ⟨_,_,rfl⟩ | omega
    obtain ⟨k,b,z⟩ := started
    have odd : ∀ i d, q i = some (k,d) → EvenP (level J k) = false := by
      intro i
      induction i with
      | zero => simp [init]
      | succ i ih =>
        have e := steps i
        generalize q i = x, c i = y, q (i+1) = w at e ih ⊢
        cases e with
        | wait => simp
        | start k' h =>
          intro d hd
          cases hd
          exact h
        | skip k' p _ =>
          intro d hd
          cases hd
          exact ih p rfl
        | take k' p _ _ =>
          intro d hd
          cases hd
          exact ih p rfl
    have tail : ∀ i, ∃ d, q (t+i) = some (k,d) := by
      intro i
      induction i with
      | zero => exact ⟨b,z⟩
      | succ i ih =>
        obtain ⟨d,l⟩ := ih
        have e := steps (t+i)
        rw [l] at e
        change ∃ d, q (t+i+1) = some (k,d)
        generalize q (t+i+1) = w, c (t+i) = y at e ⊢
        cases e <;> exact ⟨_,rfl⟩
    choose d hd using tail
    have info : ∀ i, priority g (p (t+i)) ≤ level J k ∧
        (color J (c (t+i)) = color J a.high → d (i+1) ≠ d i) ∧
        (d (i+1) ≠ d i → Event J (readFlags g r (p (t+i))) k (d i)) := by
      intro i
      have e := steps (t+i)
      rw [hd, Nat.add_assoc,hd] at e
      have lt := a.lt
      generalize d (i+1) = w, d i = y, c (t+i) = x at e ⊢
      cases e with
      | skip _ _ le => exact ⟨le,fun j => False.elim (lt.ne j),fun j => False.elim (j rfl)⟩
      | take _ _ le ev => exact ⟨le,fun _ => by cases y <;> decide,fun _ => ev⟩
    have toggles : Often (fun i => d (i+1) ≠ d i) := by
      intro n
      obtain ⟨m,l,e⟩ := many (t+n)
      exact ⟨m-t,by omega,(info _).2.1 (by rwa [Nat.add_sub_of_le (by omega : t ≤ m)])⟩
    have hits : ∀ b, Often (fun i => Event J (readFlags g r (p i)) k b) := by
      intro y n
      obtain ⟨i,l,m,u⟩ := toggle_hits toggles y n
      exact ⟨t+i,by omega,u ▸ (info i).2.2 m⟩
    have ev := h p path (by simpa only [event_free v] using hits false)
    have bad : Good false (fun i => priority g (p i)) := by
      refine ⟨_,⟨⟨t,fun i l => ?_⟩,hits true⟩,odd t b z⟩
      have e := (info (i-t)).1
      rwa [Nat.add_sub_of_le l] at e
    exact False.elim (Bool.false_ne_true (good_unique bad ev))
  · obtain ⟨m,u⟩ := no_often many
    have eq : ∀ i ≥ m, color J (c i) = color J a.low := fun i l => (two i).resolve_right (u i l)
    exact ⟨_,⟨⟨m,fun i l => (eq i l).le⟩,fun n => ⟨max m n,le_max_right _ _,eq _ (le_max_left _ _)⟩⟩,a.sign⟩



theorem check_complete (adj : color J a.high = color J a.low+1) (v : Valid g f r)
    (h : AllChallenges a (readFlags g r)) : PathCheck g f := by
  intro p path many
  let t := readFlags g r
  obtain ⟨x,hx⟩ := peak_exists (c := fun i => priority g (p i))
    (d := (up J).lo + (up J).width) (fun i => Nat.add_le_add_left (g (p i)).2.isLt.le _)
  by_cases even : EvenP x = true
  · exact ⟨_,hx,even⟩
  obtain ⟨⟨n,bd⟩,hit⟩ := hx
  obtain ⟨l,_,eq⟩ := hit n
  let k := (g (p l)).2
  have ek : level J k = x := eq
  have odd : EvenP (level J k) = false := by rw [ek]; simpa using even
  let ev := fun i d => Event J (t (p i)) k d
  let b : ℕ → Bool := Nat.rec false (fun i z => if n < i ∧ ev i z then !z else z)
  let q : ℕ → Phase J := fun i => if n < i then some (k,b i) else none
  let c := fun i => if n < i ∧ ev i (b i) then a.high else a.low
  have before : ∀ i ≤ n+1, b i = false := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro l
      change (if n < i ∧ ev i (b i) then !(b i) else b i) = false
      rw [ite_eq_right (fun h => by omega : ¬ (n < i ∧ ev i (b i)))]
      exact ih (by omega)
  have step : ∀ i, Challenge a (t (p i)) (q i) (c i) (q (i+1)) := by
    intro i
    have recb : b (i+1) = if n < i ∧ ev i (b i) then !(b i) else b i := rfl
    rcases lt_trichotomy i n with lt|rfl|lt
    · simp only [q,c,show ¬ n < i by omega,show ¬ n < i+1 by omega,false_and,ite_false]
      exact .wait
    · simp only [q,c,lt_self_iff_false,Nat.lt_succ_self,false_and,ite_false,ite_true,
        before (i+1) le_rfl]
      exact .start _ odd
    · have le : level J (t (p i)).1.2 ≤ level J k := ek.symm ▸ bd i lt.le
      simp only [q,c,lt,show n < i+1 by omega,ite_true,recb,true_and]
      split
      · exact .take k _ le ‹_›
      · exact .skip k _ le
  have ok := h p q c path (by simp [q]) step
  have visits : ∀ d, Often (fun i => ev i d) := by
    intro d
    cases d
    · simpa only [ev,t,event_free v] using many
    · change Often (fun i => priority g (p i) = level J k)
      rwa [ek]
  have often : Often (fun i => color J (c i) = color J a.high) := by
    intro j
    by_contra no
    let m := max (n+1) j
    have skip : ∀ i ≥ m, ¬ (n < i ∧ ev i (b i)) := by
      intro i l ht
      exact no ⟨i,(le_max_right _ _).trans l,by simp [c,ht]⟩
    have fixed : ∀ i ≥ m, b i = b m := by
      intro i l
      induction i,l using Nat.le_induction with
      | base => rfl
      | succ i l ih =>
        change (if n < i ∧ ev i (b i) then !(b i) else b i) = _
        rwa [ite_eq_right (skip i l)]
    obtain ⟨i,l,e⟩ := visits (b m) m
    exact skip i l ⟨(le_max_left _ _).trans l,by rwa [fixed i l]⟩
  have two : ∀ i, color J (c i) = color J a.low ∨ color J (c i) = color J a.high := by
    intro i; unfold c; split <;> simp
  exact False.elim (Bool.false_ne_true (good_unique ((high_often a adj two).mpr often) ok))

theorem path_test (adj : color J a.high = color J a.low+1) (v : Valid g f r) :
    Accept (guardTest a) none (readFlags g r) ↔ PathCheck g f :=
  guard_exact _ |>.trans ⟨check_complete adj v,check_sound v⟩

end Index
