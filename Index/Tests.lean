module
public import Index.Routes
@[expose] public section
namespace Index

abbrev Addr := List Bool
abbrev Tree (A : Type) := Addr → A

structure Band where
  lo : ℕ
  width : ℕ
  both : 2 ≤ width

def up (J : Band) : Band := ⟨J.lo + 1,J.width,J.both⟩
abbrev Color (J : Band) := Fin J.width
def color (J : Band) (k : Color J) := J.lo + k.val
abbrev Letter (J : Band) := Bool × Color J
abbrev Board (J : Band) := Tree (Letter J)
abbrev Atom (J : Band) (Q : Type) := Bool × Q × Color J
abbrev Pos (Q : Type) := Addr × Q

def chooseAt (a : Bool) (P : Bool → Prop) := if a then ∃ i, P i else ∀ i, P i

theorem choice_mono {a : Bool} {P Q : Bool → Prop} (h : ∀ i, P i → Q i) :
    chooseAt a P → chooseAt a Q := by
  cases a
  · exact fun e i => h i (e i)
  · exact fun ⟨i,e⟩ => ⟨i,h i e⟩

variable {J : Band} {Q A X Y : Type} {b : Bool}

def board (g : Board J) : Arena Addr where
  step u P := chooseAt (g u).1 (fun e => P (color J (g u).2) (e::u))
  mono _ _ _ h := choice_mono (fun _ => h _ _)

def W (g : Board J) := Win (board g) true []

theorem board_bound (g : Board J) : Bounded (board g) (J.lo+J.width) := by
  intro u P S h
  exact choice_mono (fun _ => h _ (Nat.add_lt_add_left (g u).2.isLt _) _)

theorem board_move {g : Board J} {u : Addr} {P : Val Addr} :
    Move (board g) b u P ↔
    chooseAt (decide ((g u).1 = b)) (fun e => P (color J (g u).2) (e::u)) := by
  simp only [Move,board,chooseAt]
  cases b <;> cases (g u).1 <;> simp
  tauto

structure Test (J : Band) (A Q : Type) where
  delta : Q → A → (Atom J Q → Prop) → Prop
  mono : ∀ q s (P S : Atom J Q → Prop), (∀ i, P i → S i) → delta q s P → delta q s S

def exits (J : Band) (u : Addr) (P : Val (Pos Q)) (a : Atom J Q) :=
  P (color J a.2.2) (a.1::u,a.2.1)

def run (B : Test J A Q) (t : Tree A) : Arena (Pos Q) where
  step z P := B.delta z.2 (t z.1) (exits J z.1 P)
  mono _ _ _ h := B.mono _ _ _ _ (fun _ => h _ _)

def Accept (B : Test J A Q) (q : Q) (t : Tree A) := Win (run B t) true ([],q)

def Recognizes (J : Band) (L : Tree A → Prop) :=
  ∃ (Q : Type) (_ : Fintype Q) (B : Test J A Q) (q : Q), ∀ t, Accept B q t ↔ L t

theorem run_bound (B : Test J A Q) (t : Tree A) : Bounded (run B t) (J.lo+J.width) := by
  intro z P S h
  exact B.mono _ _ _ _ (fun a => h _ (Nat.add_lt_add_left a.2.2.isLt _) _)

theorem one_step {G : Arena X} {d : ℕ} (cap : Bounded G d) (x : X) :
    Win G true x ↔ G.step x (fun _ => Win G true) := by
  constructor
  · rintro ⟨R,h⟩
    exact G.mono _ _ _ (fun _ _ e => ⟨R,R.stay _ _ _ e⟩) (R.play _ h)
  · intro e
    rcases determined cap x with h|⟨R,h⟩
    · exact h
    · exact False.elim ((R.play _ h) (G.mono _ _ _ (fun _ _ a r =>
        excludes a ⟨R,R.stay _ _ _ r⟩) e))

theorem transport {G : Arena X} {H : Arena Y} {x : X} (f : X → Y) (inj : Function.Injective f)
    (h : ∀ u (P : Val Y), Move G b u (fun k v => P k (f v)) → Move H b (f u) P)
    (w : Win G b x) : Win H b (f x) := by
  classical
  obtain ⟨R,r⟩ := w
  let E := fun y k z => ∃ u v, f u = y ∧ f v = z ∧ R.edge u k v
  refine ⟨⟨fun y => ∃ u, f u = y ∧ R.dom u,E,?_,?_,?_⟩,x,rfl,r⟩
  · rintro _ ⟨u,rfl,j⟩
    apply h
    exact move_mono (fun _ v a => ⟨u,v,rfl,rfl,a⟩) (R.play _ j)
  · rintro _ _ _ ⟨u,v,_,rfl,a⟩
    exact ⟨v,rfl,R.stay _ _ _ a⟩
  · intro p c e
    choose u v a d t using e
    apply R.parity u
    intro i
    rw [← inj ((d i).trans (a (i+1)).symm)]
    exact t i

theorem embed {G : Arena X} {H : Arena Y} {d : ℕ} (cap : Bounded G d)
    (f : X → Y) (inj : Function.Injective f)
    (h : ∀ u (P : Val Y), G.step u (fun k v => P k (f v)) ↔ H.step (f u) P)
    (x : X) : Win H true (f x) ↔ Win G true x := by
  have both : ∀ a, Win G a x → Win H a (f x) := by
    intro a
    apply transport f inj
    intro u P
    cases a
    · exact fun j t => j ((h u (fun k v => ¬ P k v)).mpr t)
    · exact (h u P).mp
  refine ⟨fun p => (determined cap x).resolve_right (fun t => excludes p (both false t)),both true⟩

theorem increasing {G H : Arena X} {x : X} (h : ∀ u P, G.step u P → H.step u P) :
    Win G true x → Win H true x :=
  transport id Function.injective_id h

def dualGame (g : Board J) : Board (up J) := fun u => (!(g u).1,(g u).2)

theorem dual_wins {g : Board J} (h : Win (board g) b []) :
    Win (board (dualGame g)) (!b) [] := by
  obtain ⟨R,r⟩ := h
  let E := fun u k v => ∃ j, k = j+1 ∧ R.edge u j v
  refine ⟨⟨R.dom,E,?_,?_,?_⟩,r⟩
  · intro u e
    rw [board_move]
    have a := board_move.mp (R.play u e)
    rw [show decide ((dualGame g u).1 = !b) = decide ((g u).1 = b) by
      change decide ((!(g u).1) = !b) = _
      cases (g u).1 <;> cases b <;> decide]
    apply choice_mono _ a
    intro i m
    exact ⟨_,by simp [color,up,dualGame,Nat.add_right_comm],m⟩
  · rintro _ _ _ ⟨_,_,e⟩
    exact R.stay _ _ _ e
  · intro p c t
    choose k h z using t
    rw [funext h]
    exact shift_good (R.parity p k z)

theorem dual_iff (g : Board J) : W (dualGame g) ↔ ¬ W g := by
  constructor
  · exact fun p q => excludes p (dual_wins q)
  · exact fun p => dual_wins ((determined (board_bound g) []).resolve_left p)

def pull (B : Test J A Q) (f : Y → A) : Test J Y Q where
  delta q s := B.delta q (f s)
  mono q s := B.mono q (f s)

end Index
