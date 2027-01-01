module
public import Index.Marked
@[expose] public section
namespace Index
variable {J K : Band} {X : Bool → Type} {Y : Bool × Bool → Type}

def tags (J : Band) : Headers J (Letter J) where
  leaf := (false,sink J false)
  neg := (false,sink J true)
  game b := (true,sink J b)
  read a := a
  pad := pad J

abbrev EvalState (X : Bool → Type) (Y : Bool × Bool → Type) :=
  Bool ⊕ (Sigma X ⊕ (Sigma Y ⊕ (Bool × Sigma Y)))

def evalState (X : Bool → Type) (s : Sigma Y) : EvalState X Y := .inr (.inr (.inl s))

def evalTest (B : ∀ i, Test K (Letter J) (X i)) (p : ∀ i, X i)
    (C : ∀ i, Test K (Marked J) (Y i)) (q : ∀ i, Y i) :
    Test K (Letter J) (EvalState X Y) where
  delta r a P := match r with
    | .inl v =>
      let b := EvenP (color J a.2)
      if a.1 then P (false,evalState X ⟨(b,v),q (b,v)⟩,base K)
      else if b then P (false,.inl (!v),base K)
      else P (false,.inr (.inl ⟨v,p v⟩),base K)
    | .inr (.inl x) =>
      (B x.1).delta x.2 a (fun z => P (z.1,.inr (.inl ⟨x.1,z.2.1⟩),z.2.2))
    | .inr (.inr (.inl y)) =>
      ∃ i, P (true,.inl i,base K) ∧ (C y.1).delta y.2 (a,i)
        (fun z => P (false,.inr (.inr (.inr (z.1,⟨y.1,z.2.1⟩))),z.2.2))
    | .inr (.inr (.inr (d,y))) => P (d,evalState X y,base K)
  mono r a _ _ h := by
    rcases r with v | (x | (y | ⟨d,y⟩))
    · dsimp only
      split
      · exact h _
      · split <;> exact h _
    · exact (B x.1).mono _ _ _ _ (fun _ => h _)
    · exact fun ⟨i,l,e⟩ => ⟨i,h _ l,(C y.1).mono _ _ _ _ (fun _ => h _) e⟩
    · exact h _

variable (B : ∀ i, Test K (Letter J) (X i)) (p : ∀ i, X i)
    (C : ∀ i, Test K (Marked J) (Y i)) (q : ∀ i, Y i)

theorem eval_leaf (v : Bool) (t : Board J) :
    Accept (evalTest B p C q) (.inl v) (header (tags J) (tags J).leaf t) ↔ Accept (B v) (p v) t := by
  rw [header,join_exact]
  let f := fun z : Pos (X v) => (z.1,(Sum.inr (.inl ⟨v,z.2⟩) : EvalState X Y))
  have inj : Function.Injective f := by rintro ⟨u,x⟩ ⟨w,y⟩; simp [f]
  have e := embed (H := run (evalTest B p C q) t) (run_bound (B v) t) f inj
    (fun _ _ => Iff.rfl) ([],p v)
  simpa only [evalTest,tags,sink_color,Bool.false_eq_true,ite_false,Accept,f] using
    (show _ ↔ _ from e)

theorem eval_neg (v : Bool) (t : Board J) :
    Accept (evalTest B p C q) (.inl v) (header (tags J) (tags J).neg t) ↔
    Accept (evalTest B p C q) (.inl (!v)) t := by
  rw [header,join_exact]
  simp only [evalTest,tags,sink_color,Bool.false_eq_true,ite_false,ite_true]

theorem eval_game (b v : Bool) (t : Board J) :
    Accept (evalTest B p C q) (.inl v) (header (tags J) ((tags J).game b) t) ↔
    Accept (evalTest B p C q) (evalState X ⟨(b,v),q (b,v)⟩) t := by
  rw [header,join_exact]
  change Accept (evalTest B p C q)
    (evalState X ⟨(EvenP (color J (sink J b)),v),q (EvenP (color J (sink J b)),v)⟩) t ↔ _
  rw [sink_color]

-- Collapse the two skeleton moves. A query enters a new term and never
-- returns to the skeleton. The assigned bit can vary at every address.
theorem eval_skeleton (g : Board (up J)) (t : Tree (Board J)) (d : Tree Bool)
    (e : ∀ u i, Accept (evalTest B p C q) (.inl i) (t u) ↔ i = d u) (k : Bool × Bool) :
    Accept (evalTest B p C q) (evalState X ⟨k,q k⟩)
      (encode (termLayout (tags J)) (fun u => (g u,t u))) ↔
    Accept (C k) (q k) (withMarks g d) := by
  rw [← collapse_exact]
  let f := fun z : Pos (Y k) => (z.1,evalState X (Y := Y) ⟨k,z.2⟩)
  have inj : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨w,y⟩
    simp [f,evalState]
  apply embed (run_bound (C k) (withMarks g d)) f inj _ ([],q k)
  rintro ⟨u,y⟩ P
  have bot : ∀ c : Color K, max c (base K) = c :=
    fun c => max_eq_left (show (base K).val ≤ c.val from Nat.zero_le _)
  change (C k).delta y (g u,d u) (fun z =>
      P (color K z.2.2) (z.1::u,evalState X ⟨k,z.2.1⟩)) ↔
    ∃ i, Accept (evalTest B p C q) (.inl i) (t u) ∧
      (C k).delta y (g u,i) (fun z =>
        P (color K (max z.2.2 (base K))) (z.1::u,evalState X ⟨k,z.2.1⟩))
  simp only [e,bot,exists_eq_left]

variable {D S T : Board J → Prop}

theorem actual_bits
    (leaves : ∀ x, D x → ∃ i, (S x → i = true) ∧ (T x → i = false) ∧
      ∀ j, Accept (B j) (p j) x ↔ j = i)
    (games : ∀ k g d, Accept (C k) (q k) (withMarks g d) ↔ (result k.1 g d ↔ k.2 = true))
    (x : Term J D) :
    ∃ i, Values S T x i ∧ ∀ j, Accept (evalTest B p C q) (.inl j) (render (tags J) x) ↔ j = i := by
  induction x with
  | leaf y =>
    obtain ⟨i,a,b,e⟩ := leaves y.val y.property
    exact ⟨i,⟨a,b⟩,fun j => (eval_leaf B p C q j y.val).trans (e j)⟩
  | neg y ih =>
    obtain ⟨i,h,e⟩ := ih
    refine ⟨!i,by simpa only [Values,Bool.not_not] using h,fun j => ?_⟩
    rw [render,eval_neg,e]
    cases j <;> cases i <;> decide
  | call b g f ih =>
    classical
    choose d v e using ih
    let i := decide (result b g d)
    have bit : result b g d ↔ i = true := decide_eq_true_iff.symm
    refine ⟨i,⟨d,v,bit⟩,fun j => ?_⟩
    rw [render,eval_game,eval_skeleton B p C q g _ d e (b,j),games]
    change (result b g d ↔ j = true) ↔ _
    rw [bit]
    cases j <;> cases i <;> decide

end Index
