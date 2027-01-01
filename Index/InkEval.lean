module
public import Index.InkGrammar
public import Index.Possible
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {R : Type} {J K : Band} {X : Bool → Type} {Y : Bool × Bool → Type}

def evalTest (B : ∀ i, Test K (Ink J R) (X i)) (p : ∀ i, X i)
    (C : ∀ i, Test K (Marked J) (Y i)) (q : ∀ i, Y i) :
    Test K (Ink J R) (EvalState X Y) where
  delta r a P := match r with
    | .inl v =>
      let b := EvenP (color J (castGame a).2)
      if (castGame a).1 then P (false,evalState X ⟨(b,v),q (b,v)⟩,base K)
      else if b then P (false,.inl (!v),base K)
      else P (false,.inr (.inl ⟨v,p v⟩),base K)
    | .inr (.inl x) =>
      (B x.1).delta x.2 a (fun z => P (z.1,.inr (.inl ⟨x.1,z.2.1⟩),z.2.2))
    | .inr (.inr (.inl y)) =>
      ∃ i, P (true,.inl i,base K) ∧ (C y.1).delta y.2 (castGame a,i)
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

variable (B : ∀ i, Test K (Ink J R) (X i)) (p : ∀ i, X i)
    (C : ∀ i, Test K (Marked J) (Y i)) (q : ∀ i, Y i)

theorem eval_leaf (v : Bool) (t : Page J R) :
    Accept (evalTest B p C q) (.inl v) (header (stamps J R) (stamps J R).leaf t) ↔ Accept (B v) (p v) t := by
  rw [header,join_exact]
  let f := fun z : Pos (X v) => (z.1,(Sum.inr (.inl ⟨v,z.2⟩) : EvalState X Y))
  have inj : Function.Injective f := by rintro ⟨u,x⟩ ⟨w,y⟩; simp [f]
  have e := embed (H := run (evalTest B p C q) t) (run_bound (B v) t) f inj
    (fun _ _ => Iff.rfl) ([],p v)
  simpa only [evalTest,stamps,castGame,tags,sink_color,Bool.false_eq_true,ite_false,Accept,f] using
    (show _ ↔ _ from e)

theorem eval_neg (v : Bool) (t : Page J R) :
    Accept (evalTest B p C q) (.inl v) (header (stamps J R) (stamps J R).neg t) ↔
    Accept (evalTest B p C q) (.inl (!v)) t := by
  rw [header,join_exact]
  simp only [evalTest,stamps,castGame,tags,sink_color,Bool.false_eq_true,ite_false,ite_true]

theorem eval_game (b v : Bool) (t : Page J R) :
    Accept (evalTest B p C q) (.inl v) (header (stamps J R) ((stamps J R).game b) t) ↔
    Accept (evalTest B p C q) (evalState X ⟨(b,v),q (b,v)⟩) t := by
  rw [header,join_exact]
  change Accept (evalTest B p C q)
    (evalState X ⟨(EvenP (color J (sink J b)),v),q (EvenP (color J (sink J b)),v)⟩) t ↔ _
  rw [sink_color]

-- Collapse the two skeleton moves. A query enters a new term and never
-- returns to the skeleton. The assigned bit can vary at every address.
theorem eval_skeleton (g : Board (up J)) (t : Tree (Page J R)) (d : Tree Bool)
    (e : ∀ u i, Accept (evalTest B p C q) (.inl i) (t u) ↔ i = d u) (k : Bool × Bool) :
    Accept (evalTest B p C q) (evalState X ⟨k,q k⟩)
      (encode (termLayout (stamps J R)) (fun u => (g u,t u))) ↔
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

variable {D S T : Page J R → Prop}

theorem actual_bits
    (leaves : ∀ x, D x → ∃ i, (S x → i = true) ∧ (T x → i = false) ∧
      ∀ j, Accept (B j) (p j) x ↔ j = i)
    (games : ∀ k g d, Accept (C k) (q k) (withMarks g d) ↔ (result k.1 g d ↔ k.2 = true))
    (x : Term J D) :
    ∃ i, Values S T x i ∧ ∀ j, Accept (evalTest B p C q) (.inl j) (render (stamps J R) x) ↔ j = i := by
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

theorem eval_chosen (g : Board (up J)) (t : Tree (Page J R)) (d : Tree Bool)
    (e : ∀ u, Accept (evalTest B p C q) (.inl (d u)) (t u)) (k : Bool × Bool)
    (win : Accept (C k) (q k) (withMarks g d)) :
    Accept (evalTest B p C q) (evalState X ⟨k,q k⟩)
      (encode (termLayout (stamps J R)) (fun u => (g u,t u))) := by
  rw [← collapse_exact]
  let f := fun z : Pos (Y k) => (z.1,evalState X (Y := Y) ⟨k,z.2⟩)
  have inj : Function.Injective f := by
    rintro ⟨u,x⟩ ⟨w,y⟩
    simp [f,evalState]
  refine transport f inj ?_ win
  rintro ⟨u,y⟩ P h
  refine ⟨d u,e u,?_⟩
  change (C k).delta y (g u,d u) (fun z =>
    P (color K (max z.2.2 (base K))) (z.1::u,evalState X ⟨k,z.2.1⟩))
  have bot : ∀ c : Color K, max c (base K) = c :=
    fun c => max_eq_left (show (base K).val ≤ c.val from Nat.zero_le _)
  simp only [bot]
  exact h

theorem eval_coverage {E : Page J R → Prop}
    (leaf : ∀ t, E t → ∃ i, Accept (B i) (p i) t)
    (game : ∀ k g d, Accept (C k) (q k) (withMarks g d) ↔ (result k.1 g d ↔ k.2 = true))
    (x : Term J E) :
    ∃ i, Accept (evalTest B p C q) (.inl i) (render (stamps J R) x) := by
  induction x with
  | leaf t =>
    obtain ⟨i,r⟩ := leaf t.val t.property
    exact ⟨i,(eval_leaf B p C q i _).mpr r⟩
  | neg y ih =>
    obtain ⟨i,r⟩ := ih
    refine ⟨!i,?_⟩
    rwa [render,eval_neg,Bool.not_not]
  | call b g f ih =>
    choose d e using ih
    let i := decide (result b g d)
    refine ⟨i,?_⟩
    rw [render,eval_game]
    exact eval_chosen B p C q g _ d e (b,i) ((game _ _ _).mpr decide_eq_true_iff.symm)

theorem forms_inclusion {D E : Page J R → Prop} (sub : ∀ t, D t → E t) (x : Term J D) :
    Layouts J E (render (stamps J R) x) := by
  induction x with
  | leaf t => exact ⟨.leaf ⟨_,sub t.val t.property⟩,rfl⟩
  | neg y ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨.neg z,by rw [render,render,h]⟩
  | call b g f ih =>
    unfold Layouts at ih
    choose s e using ih
    exact ⟨.call b g s,by simp only [render,e]⟩


variable {X : Bool → Type} (B : ∀ i, Test K (Ink J R) (X i)) (p : ∀ i, X i)
    (U : Bool × Bool → Test K (Marked J) Unit)

theorem possible_skeleton (g : Board (up J)) (t : Tree (Page J R)) (k : Bool × Bool) :
    Accept (evalTest B p U (fun _ => ())) (evalState X (Y := fun _ => Unit) ⟨k,()⟩)
      (encode (termLayout (stamps J R)) (fun u => (g u,t u))) ↔
    Accept (selectTest (U k)) () (fun u =>
      (g u,fun i => Accept (evalTest B p U (fun _ => ())) (.inl i) (t u))) := by
  rw [← collapse_exact]
  let f := fun z : Pos Unit => (z.1,evalState X (Y := fun _ => Unit) ⟨k,()⟩)
  have inj : Function.Injective f := by rintro ⟨u,⟨⟩⟩ ⟨v,⟨⟩⟩; simp [f]
  apply embed (run_bound (selectTest (U k)) _) f inj _ ([],())
  rintro ⟨u,⟨⟩⟩ P
  have bot : ∀ c : Color K, max c (base K) = c :=
    fun c => max_eq_left (show (base K).val ≤ c.val from Nat.zero_le _)
  change (∃ i, Accept (evalTest B p U (fun _ => ())) (.inl i) (t u) ∧
      (U k).delta () (g u,i) (fun z =>
        P (color K z.2.2) (z.1::u,evalState X ⟨k,()⟩))) ↔
    ∃ i, Accept (evalTest B p U (fun _ => ())) (.inl i) (t u) ∧
      (U k).delta () (g u,i) (fun z =>
        P (color K (max z.2.2 (base K))) (z.1::u,evalState X ⟨k,()⟩))
  simp only [bot]

theorem possible_exact {D S T : Page J R → Prop} (dis : ∀ x, S x → ¬ T x)
    (leaf : ∀ i x, Accept (B i) (p i) x ↔ (S x → i = true) ∧ (T x → i = false))
    (game : ∀ k g d, Accept (U k) () (withMarks g d) ↔ (result k.1 g d ↔ k.2 = true))
    (x : Term J D) (i : Bool) :
    Accept (evalTest B p U (fun _ => ())) (.inl i) (render (stamps J R) x) ↔ Values S T x i := by
  induction x generalizing i with
  | leaf t => rw [render,eval_leaf,leaf,Values]
  | neg t ih => rw [render,eval_neg,ih,Values]
  | call b g f ih =>
    rw [render,eval_game,possible_skeleton]
    simp only [ih]
    rw [select_exact _ _ _ (fun u => values_exist dis (f u)),Values]
    exact exists_congr (fun d => and_congr_right (fun _ => game (b,i) g d))


theorem eval_order (pos : ∀ i, OrderedTest below (B i)) :
    OrderedTest below (evalTest B p C q) := by
  rintro r (a|a) (b|b) h P
  · change a = b at h
    subst b
    exact id
  · exact False.elim h
  · exact False.elim h
  · rcases r with v | (x | (y | ⟨d,y⟩))
    · exact id
    · exact pos x.1 x.2 _ _ h _
    · exact id
    · exact id

end Cost
end Index
