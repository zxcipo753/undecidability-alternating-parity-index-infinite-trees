module
public import Index.Prescribed
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {A : Type}

def fixedUnit (J : Band) (b : Bool) : Test (up J) (Marked J) Unit where
  delta _ z P :=
    if z.1.1 = b then P (z.2,(),z.1.2)
    else chooseAt z.1.1 (fun i => P (i,(),z.1.2))
  mono _ _ _ _ h := by
    split
    · exact h _
    · exact choice_mono (fun _ => h _)

theorem fixed_unit_exact (b : Bool) (g : Board (up J)) (d : Tree Bool) :
    Accept (fixedUnit J b) () (withMarks g d) ↔ result b g d := by
  have cap : Bounded (restricted g b d) ((up J).lo+(up J).width) := by
    intro u P S h
    simp only [restricted]
    split
    · exact h _ (Nat.add_lt_add_left (g u).2.isLt _) _
    · exact board_bound g u P S h
  exact embed cap (fun u => (u,())) (fun _ _ e => congrArg Prod.fst e) (fun _ _ => Iff.rfl) []

theorem unit_games (room : (up (up J)).lo + J.width ≤ K.width) (lo : K.lo = 0)
    (k : Bool × Bool) :
    ∃ B : Test K (Marked J) Unit, ∀ g d,
      Accept B () (withMarks g d) ↔ (result k.1 g d ↔ k.2 = true) := by
  let B := fixedUnit J k.1
  cases v : k.2
  · let f := fun i : Color (up (up J)) =>
      (⟨color (up (up J)) i,lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) room⟩ : Color K)
    have e : ∀ c, color K (f c) = color (up (up J)) c := by simp [f,color,lo]
    refine ⟨widen (dualTest B) f,fun g d => ?_⟩
    unfold Accept
    rw [widen_run _ _ e]
    simp only [Bool.false_eq_true,iff_false,← fixed_unit_exact]
    exact ⟨fun x y => excludes x (dual_move y),fun n =>
      dual_move ((determined (run_bound B _) ([],())).resolve_left n)⟩
  · have r : (up J).lo + J.width ≤ K.width := by
      simp only [up] at room ⊢
      omega
    let f := fun i : Color (up J) =>
      (⟨color (up J) i,lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) r⟩ : Color K)
    have e : ∀ c, color K (f c) = color (up J) c := by simp [f,color,lo]
    refine ⟨widen B f,fun g d => ?_⟩
    unfold Accept
    rw [widen_run _ _ e]
    exact (fixed_unit_exact _ _ _).trans (by simp)

def selectTest (B : Test K (A × Bool) Unit) : Test K (A × (Bool → Prop)) Unit where
  delta _ z P := ∃ i, z.2 i ∧ B.delta () (z.1,i) P
  mono _ _ _ _ m := fun ⟨i,y,p⟩ => ⟨i,y,B.mono _ _ _ _ m p⟩

-- There is a single control state. The mark picked by a winning region
-- is therefore a function of the address, shared by all plays.
theorem select_exact (B : Test K (A × Bool) Unit) (g : Tree A) (L : Tree (Bool → Prop))
    (h : ∀ u, ∃ i, L u i) :
    Accept (selectTest B) () (fun u => (g u,L u)) ↔
      ∃ d : Tree Bool, (∀ u, L u (d u)) ∧ Accept B () (fun u => (g u,d u)) := by
  constructor
  · rintro ⟨R,r⟩
    have pick : ∀ u, ∃ i, L u i ∧ (R.dom (u,()) →
        B.delta () (g u,i) (exits K u (R.edge (u,())))) := by
      intro u
      by_cases m : R.dom (u,())
      · obtain ⟨i,l,e⟩ := R.play _ m
        exact ⟨i,l,fun _ => e⟩
      · obtain ⟨i,l⟩ := h u
        exact ⟨i,l,fun e => False.elim (m e)⟩
    choose d ok step using pick
    exact ⟨d,ok,⟨R.dom,R.edge,fun z => step z.1,R.stay,R.parity⟩,r⟩
  · rintro ⟨d,ok,e⟩
    exact increasing (G := run B (fun u => (g u,d u))) (fun z _ p => ⟨d z.1,ok _,p⟩) e

variable {X : Bool → Type} (B : ∀ i, Test K (Letter J) (X i)) (p : ∀ i, X i)
    (C : Bool × Bool → Test K (Marked J) Unit)

theorem possible_skeleton (g : Board (up J)) (t : Tree (Board J)) (k : Bool × Bool) :
    Accept (evalTest B p C (fun _ => ())) (evalState X (Y := fun _ => Unit) ⟨k,()⟩)
      (encode (termLayout (tags J)) (fun u => (g u,t u))) ↔
    Accept (selectTest (C k)) () (fun u =>
      (g u,fun i => Accept (evalTest B p C (fun _ => ())) (.inl i) (t u))) := by
  rw [← collapse_exact]
  let f := fun z : Pos Unit => (z.1,evalState X (Y := fun _ => Unit) ⟨k,()⟩)
  have inj : Function.Injective f := by rintro ⟨u,⟨⟩⟩ ⟨v,⟨⟩⟩; simp [f]
  apply embed (run_bound (selectTest (C k)) _) f inj _ ([],())
  rintro ⟨u,⟨⟩⟩ P
  have bot : ∀ c : Color K, max c (base K) = c :=
    fun c => max_eq_left (show (base K).val ≤ c.val from Nat.zero_le _)
  change (∃ i, Accept (evalTest B p C (fun _ => ())) (.inl i) (t u) ∧
      (C k).delta () (g u,i) (fun z =>
        P (color K z.2.2) (z.1::u,evalState X ⟨k,()⟩))) ↔
    ∃ i, Accept (evalTest B p C (fun _ => ())) (.inl i) (t u) ∧
      (C k).delta () (g u,i) (fun z =>
        P (color K (max z.2.2 (base K))) (z.1::u,evalState X ⟨k,()⟩))
  simp only [bot]

theorem possible_exact {D S T : Board J → Prop} (dis : ∀ x, S x → ¬ T x)
    (leaf : ∀ i x, Accept (B i) (p i) x ↔ (S x → i = true) ∧ (T x → i = false))
    (game : ∀ k g d, Accept (C k) () (withMarks g d) ↔ (result k.1 g d ↔ k.2 = true))
    (x : Term J D) (i : Bool) :
    Accept (evalTest B p C (fun _ => ())) (.inl i) (render (tags J) x) ↔ Values S T x i := by
  induction x generalizing i with
  | leaf t => rw [render,eval_leaf,leaf,Values]
  | neg t ih => rw [render,eval_neg,ih,Values]
  | call b g f ih =>
    rw [render,eval_game,possible_skeleton]
    simp only [ih]
    rw [select_exact _ _ _ (fun u => values_exist dis (f u)),Values]
    exact exists_congr (fun d => and_congr_right (fun _ => game (b,i) g d))

end Index
