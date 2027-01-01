module
public import Index.Walks
public import Index.Markers
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {g : Board J} {b : Bool}

def restricted (g : Board J) (b : Bool) (d : Tree Bool) : Arena Addr where
  step u P := if (g u).1 = b then P (color J (g u).2) (d u::u) else (board g).step u P
  mono u P S h := by
    split
    · exact h _ _
    · exact (board g).mono _ _ _ h

def result (b : Bool) (g : Board J) (d : Tree Bool) := Win (restricted g b d) true []

theorem restrict_player (a : Win (board g) b []) : ∃ d, Win (restricted g b d) b [] := by
  obtain ⟨R,t⟩ := a
  have pick : ∀ u, ∃ i, R.dom u → R.edge u (color J (g u).2) (i::u) := by
    intro u
    by_cases h : R.dom u
    · obtain ⟨i,e⟩ := some_edge R h
      exact ⟨i,fun _ => e⟩
    · exact ⟨false,fun e => False.elim (h e)⟩
  choose d e using pick
  refine ⟨d,⟨R.dom,R.edge,?_,R.stay,R.parity⟩,t⟩
  intro u h
  have s := R.play _ h
  cases b
  · intro z
    simp only [restricted] at z
    split at z
    · exact z (e _ h)
    · exact s z
  · change (restricted g true d).step u (R.edge u)
    unfold restricted
    simp only
    split
    · exact e _ h
    · exact s

theorem result_forced (l : W g ↔ b = false) (d : Tree Bool) :
    result b g d ↔ (!b) = true := by
  cases b
  · refine iff_of_true (increasing ?_ (l.mpr rfl)) rfl
    intro u P
    simp only [restricted,board,chooseAt]
    cases (g u).1
    · exact fun e => e _
    · exact id
  · refine iff_of_false (fun w => ?_) (by decide)
    have p : W g := increasing (G := restricted g true d) (by
      intro u P
      simp only [restricted,board,chooseAt]
      cases (g u).1
      · exact id
      · exact fun e => ⟨d u,e⟩) w
    exact Bool.false_ne_true (l.mp p).symm

theorem result_witness (l : W g ↔ b = true) : ∃ d, result b g d ↔ b = true := by
  cases b
  · obtain ⟨d,h⟩ := restrict_player ((determined (board_bound g) []).resolve_left
      (fun p => Bool.false_ne_true (l.mp p)))
    exact ⟨d,iff_of_false (fun e => excludes e h) Bool.false_ne_true⟩
  · obtain ⟨d,h⟩ := restrict_player (l.mpr rfl)
    exact ⟨d,iff_of_true h rfl⟩

variable {A Q : Type} {D : Tree A → Prop}

inductive Term (J : Band) (D : Tree A → Prop) where
  | leaf (x : Subtype D)
  | neg (t : Term J D)
  | call (b : Bool) (g : Board (up J)) (f : Tree (Term J D))

structure Headers (J : Band) (A : Type) where
  leaf : A
  neg : A
  game : Bool → A
  read : Letter (up J) → A
  pad : A

def termLayout (H : Headers J A) : Layout (Letter (up J) × Tree A) A :=
  ⟨fun s => H.read s.1,fun _ => H.pad,Prod.snd⟩

def header (H : Headers J A) (a : A) (t : Tree A) :=
  joinAt a t (fun _ => H.pad)

def render (H : Headers J A) : Term J D → Tree A
  | .leaf x => header H H.leaf x.val
  | .neg t => header H H.neg (render H t)
  | .call b g f => header H (H.game b) (encode (termLayout H) (fun u => (g u,render H (f u))))

def Values (S T : Tree A → Prop) : Term J D → Bool → Prop
  | .leaf x, i => (S x → i = true) ∧ (T x → i = false)
  | .neg t, i => Values S T t (!i)
  | .call a g f, i => ∃ d : Tree Bool, (∀ u, Values S T (f u) (d u)) ∧
      (result a g d ↔ i = true)

def Signed (S T : Tree A → Prop) (i : Bool) (x : Term J D) := ∀ j, Values S T x j → j = i

theorem values_exist {S T : Tree A → Prop} (dis : ∀ x, S x → ¬ T x)
    (x : Term J D) : ∃ i, Values S T x i := by
  induction x with
  | leaf y =>
    by_cases h : S y
    · exact ⟨true,fun _ => rfl,fun t => False.elim (dis _ h t)⟩
    · exact ⟨false,fun s => False.elim (h s),fun _ => rfl⟩
  | neg t ih =>
    obtain ⟨i,h⟩ := ih
    exact ⟨!i,by simpa only [Values,Bool.not_not]⟩
  | call a g f ih =>
    choose d h using ih
    exact ⟨decide (result a g d),d,h,decide_eq_true_iff.symm⟩

variable {S T : Tree A → Prop}

theorem neg_sign {x : Term J D} (h : Signed S T b x) :
    Signed S T (!b) (.neg x) := by
  intro j l
  have e := h (!j) l
  rw [← e,Bool.not_not]

theorem fixed_sign (b : Bool) (g : Board (up J)) (l : W g ↔ b = false) (s : Term J D) :
    Signed S T (!b) (.call b g (fun _ => s)) := by
  rintro j ⟨d,_,e⟩
  exact Bool.eq_iff_iff.mpr (e.symm.trans (result_forced l d))

theorem marked_sign (b : Bool) (g : Board (up J)) (l : W g ↔ b = true)
    (x y : Term J D) (s : Signed S T true x) (t : Signed S T false y) :
    ∃ r : Tree Bool, Signed S T b (.call b g (fun u => if r u then x else y)) := by
  obtain ⟨d,e⟩ := result_witness l
  refine ⟨d,?_⟩
  rintro j ⟨q,h,p⟩
  have eq : q = d := by
    funext u
    have f := h u
    cases z : d u <;> simp only [z,Bool.false_eq_true,ite_false,ite_true] at f
    · exact t _ f
    · exact s _ f
  rw [eq] at p
  exact Bool.eq_iff_iff.mpr (p.symm.trans e)

end Index
