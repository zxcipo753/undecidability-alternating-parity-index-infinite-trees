module
public import Index.Family
@[expose] public section
namespace Index
open scoped Classical

inductive Mark where
  | free
  | stop
  | force (i : Bool)
  deriving DecidableEq

open Mark

def Lower (m : Mark) := m = free ∨ m = stop
def Raises (m n : Mark) := m = n ∨ (Lower m ∧ ∃ i, n = force i)
def Adam (m : Mark) (P : Bool → Prop) : Prop :=
  match m with
  | free => ∀ e, P e
  | stop => False
  | force i => P i

variable {J : Band} {g : Board J} {f h : Tree Mark}

def legal (a : Bool) (m : Mark) (P : Bool → Prop) :=
  if a then ∃ i, P i else Adam m P

def modified (g : Board J) (f : Tree Mark) : Arena Addr where
  step u P := legal (g u).1 (f u) (fun i => P (color J (g u).2) (i::u))
  mono u P S l := by
    unfold legal
    split
    · exact fun ⟨i,r⟩ => ⟨i,l _ _ r⟩
    · cases f u with
      | free => exact fun t i => l _ _ (t i)
      | stop => exact id
      | force i => exact l _ _

def Branch (p : ℕ → Addr) := p 0 = [] ∧ ∀ i, ∃ d, p (i+1) = d :: p i
def IsFree (g : Board J) (f : Tree Mark) (u : Addr) := (g u).1 = false ∧ f u = free
def PathCheck (g : Board J) (f : Tree Mark) :=
  ∀ p, Branch p → Often (fun i => IsFree g f (p i)) → Good true (fun i => color J (g (p i)).2)
def F (g : Board J) (f : Tree Mark) := PathCheck g f ∧ Win (modified g f) true []

theorem raises_game (e : ∀ u, (g u).1 = false → Raises (f u) (h u)) :
    F g f → F g h := by
  rintro ⟨path,w⟩
  constructor
  · intro p branch many
    apply path p branch
    intro i
    obtain ⟨j,l,a,m⟩ := many i
    refine ⟨j,l,a,?_⟩
    rcases e _ a with eq|⟨_,k,r⟩
    · exact eq.trans m
    · rw [m] at r; contradiction
  · apply increasing _ w
    intro u P
    simp only [modified,legal]
    split
    · exact id
    · rename_i r
      rcases e u (by simpa using r) with eq|⟨l,i,s⟩
      · rw [eq]; exact id
      · rw [s]
        rcases l with a|a <;> rw [a]
        · exact fun t => t i
        · exact False.elim

-- Reachability refers to the entire direction history in the unfolding.
inductive Reach (g : Board J) (R : Region (board g) true) : Addr → Prop where
  | root : Reach g R []
  | next {u : Addr} {i : Bool} : Reach g R u →
      R.edge u (color J (g u).2) (i::u) → Reach g R (i::u)

theorem lower_witness (w : W g) : ∃ f : Tree Mark, (∀ u, Lower (f u)) ∧ F g f := by
  obtain ⟨R,t⟩ := w
  let f := fun u => if Reach g R u then free else stop
  have sub : ∀ u, Reach g R u → R.dom u := by
    intro u h
    cases h with
    | root => exact t
    | next _ r => exact R.stay _ _ _ r
  refine ⟨f,fun u => ?_,?_,?_⟩
  · unfold f; split <;> simp [Lower]
  · intro p branch many
    apply R.parity p
    intro i
    obtain ⟨j,l,own,a⟩ := many (i+1)
    have hj : Reach g R (p j) := by simpa [f] using a
    have back : ∀ k, Reach g R (p (k+1)) →
        Reach g R (p k) ∧ R.edge (p k) (color J (g (p k)).2) (p (k+1)) := by
      intro k h
      obtain ⟨d,e⟩ := branch.2 k
      rw [e] at h ⊢
      cases h with
      | next q z => exact ⟨q,z⟩
    suffices Reach g R (p (i+1)) from (back i this).2
    clear a own
    induction j,l using Nat.le_induction with
    | base => exact hj
    | succ k _ ih => exact ih (back k hj).1
  · let E := fun u k v => R.edge u k v ∧ Reach g R v
    refine ⟨⟨Reach g R,E,?_,fun _ _ _ e => e.2,?_⟩,.root⟩
    · intro u l
      have a : (board g).step u (R.edge u) := R.play _ (sub _ l)
      change (modified g f).step u (E u)
      simp only [modified,legal,f,ite_eq_left l,Adam]
      have c := choice_mono (Q := fun i => E u (color J (g u).2) (i::u))
        (a := (g u).1) (P := fun i => R.edge u (color J (g u).2) (i::u))
        (fun _ r => ⟨r,.next l r⟩) a
      exact c
    · exact fun p c e => R.parity p c (fun i => (e i).1)

theorem upper_witness (w : ¬ W g) :
    ∃ i : Tree Bool, ¬ F g (fun u => force (i u)) := by
  obtain ⟨R,t⟩ := (determined (board_bound g) []).resolve_left w
  have pick : ∀ u, ∃ i, R.dom u → R.edge u (color J (g u).2) (i::u) := by
    intro u
    by_cases a : R.dom u
    · obtain ⟨i,h⟩ := some_edge R a
      exact ⟨i,fun _ => h⟩
    · exact ⟨false,fun e => False.elim (a e)⟩
  choose i r using pick
  refine ⟨i,fun h => excludes h.2 ⟨⟨R.dom,R.edge,?_,R.stay,R.parity⟩,t⟩⟩
  intro u e
  have a := R.play u e
  change ¬ (board g).step u (fun k y => ¬ R.edge u k y) at a
  change ¬ (modified g (fun v => force (i v))).step u (fun k y => ¬ R.edge u k y)
  simp only [board,chooseAt] at a
  simp only [modified,legal,Adam]
  split
  · rw [ite_eq_left ‹_›] at a; exact a
  · exact fun m => m (r u e)

abbrev Decor (J : Band) := Letter J × Mark

def decorate (g : Board J) (f : Tree Mark) : Tree (Decor J) :=
  fun u => (g u,if (g u).1 then free else f u)

variable {Q : Type}

def PositiveOrder (B : Test J (Decor (up J)) Q) :=
  ∀ q k m i P, Lower m → B.delta q ((false,k),m) P → B.delta q ((false,k),force i) P

def lowerJoin (B : Test J (Decor (up J)) Q) : Test J (Letter (up J)) Q where
  delta q a P := if a.1 then B.delta q (a,free) P
    else B.delta q (a,free) P ∨ B.delta q (a,stop) P
  mono q a P S e := by
    split
    · exact B.mono _ _ _ _ e
    · exact Or.imp (B.mono _ _ _ _ e) (B.mono _ _ _ _ e)

theorem sandwich_left (B : Test J (Decor (up J)) Q) (q : Q) (g : Board (up J))
    (l : ∀ u, Lower (f u)) :
    Accept B q (decorate g f) → Accept (lowerJoin B) q g := by
  apply increasing
  rintro ⟨u,r⟩ P
  simp only [run,lowerJoin,decorate]
  split
  · exact id
  · rcases l u with e|e <;> rw [e]
    · exact Or.inl
    · exact Or.inr

theorem sandwich_right {B : Test J (Decor (up J)) Q} (pos : PositiveOrder B)
    (q : Q) (g : Board (up J)) (i : Tree Bool) :
    Accept (lowerJoin B) q g → Accept B q (decorate g (fun u => force (i u))) := by
  apply increasing
  rintro ⟨u,r⟩ P
  simp only [run,lowerJoin,decorate]
  cases g u with
  | mk a k =>
    cases a
    · exact Or.rec (pos r k free (i u) _ (Or.inl rfl)) (pos r k stop (i u) _ (Or.inr rfl))
    · exact id

def PresentsF (B : Test J (Decor (up J)) Q) (q : Q) :=
  ∀ g f, Accept B q (decorate g f) ↔ F g f

-- Lemma 7.1
theorem positive (J : Band) :
    (∀ (g : Board (up J)) f h, (∀ u, (g u).1 = false → Raises (f u) (h u)) → F g f → F g h) ∧
    ¬ ∃ (Q : Type) (_ : Fintype Q) (B : Test J (Decor (up J)) Q) (q : Q),
      PositiveOrder B ∧ PresentsF B q := by
  refine ⟨fun _ _ _ => raises_game,?_⟩
  rintro ⟨Q,fin,B,q,pos,exactB⟩
  apply strictness J
  refine ⟨Q,fin,lowerJoin B,q,fun g => ⟨?_,?_⟩⟩
  · intro h
    by_contra z
    obtain ⟨i,r⟩ := upper_witness z
    exact r ((exactB g _).mp (sandwich_right pos q g i h))
  · intro h
    obtain ⟨f,l,r⟩ := lower_witness h
    exact sandwich_left B q g l ((exactB _ _).mpr r)

end Index
