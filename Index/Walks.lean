module
public import Index.Diagonal
@[expose] public section
namespace Index
open scoped Classical
variable {X : Type} {le : X → X → Prop} {x y z : X} {n : ℕ}

def Comparable (le : X → X → Prop) (x y : X) := le x y ∨ le y x

inductive Walk (le : X → X → Prop) : ℕ → X → X → Prop where
  | refl (x : X) : Walk le 0 x x
  | step {x y z : X} {n : ℕ} : Comparable le x y → Walk le n y z → Walk le (n+1) x z

theorem walk_append (h : Walk le n x y) (e : Comparable le y z) : Walk le (n+1) x z := by
  induction h with
  | refl => exact .step e (.refl _)
  | step c _ ih => exact .step c (ih e)

theorem walk_reverse (h : Walk le n x y) : Walk le n y x := by
  induction h with
  | refl => exact .refl _
  | step c _ ih => exact walk_append ih c.symm

theorem walk_map (f : X → X) (m : ∀ x y, le x y → le (f x) (f y)) (h : Walk le n x y) :
    Walk le n (f x) (f y) := by
  induction h with
  | refl => exact .refl _
  | step c _ ih => exact .step (Or.imp (m _ _) (m _ _) c) ih

def Upper (le : X → X → Prop) (P : X → Prop) := ∀ x y, le x y → P x → P y

-- Abstract the order-theoretic argument from the tree implementation.
-- The two choices of operation are indexed by true (E) and false (A).
structure Substitutions (J : Band) (X : Type) where
  below : X → X → Prop
  refl : ∀ x, below x x
  trans : ∀ x y z, below x y → below y z → below x z
  sign : Bool → X → Prop
  apart : ∀ x y, sign true x → sign false y → ¬ Comparable below x y
  node : Bool → Board (up J) → Tree X → X
  monotone : ∀ b g a c, (∀ u, below (a u) (c u)) → below (node b g a) (node b g c)
  forced : ∀ b g, (W g ↔ b = false) → ∀ s, sign (!b) (node b g (fun _ => s))
  marked : ∀ b g, (W g ↔ b = true) → ∀ x y, sign true x → sign false y →
    ∃ r : Tree Bool, sign b (node b g (fun u => if r u then x else y))
  constant_test : ∀ b s P, Upper below P → Recognizes J (fun g => P (node b g (fun _ => s)))

variable {J : Band}

def Goes (b : Bool) (le : X → X → Prop) (x y : X) := if b then le x y else le y x

theorem block_turn (T : Substitutions J X) (b : Bool) (n : ℕ)
    (short : ∀ i ≤ n+1, ∀ x y, T.sign true x → T.sign false y → ¬ Walk T.below i x y)
    {x u v y : X} (pos : T.sign true x) (neg : T.sign false y)
    (a : Goes b T.below x u) (c : Goes b T.below v u) (tail : Walk T.below n v y) : False := by
  let H := fun z => ∃ p t, T.sign b p ∧ Walk T.below n p t ∧ Goes b T.below t z
  have excludesH : ∀ z, T.sign (!b) z → ¬ H z := by
    rintro z e ⟨p,t,s,w,d⟩
    cases b
    · exact short _ le_rfl z p e s (walk_reverse (walk_append w (Or.inr d)))
    · exact short _ le_rfl p z s e (walk_append w (Or.inl d))
  have pull : ∀ g, (W g ↔ b = true) → H (T.node b g (fun _ => u)) := by
    intro g result
    obtain ⟨r,h⟩ := T.marked b g result x y pos neg
    let f := fun z => T.node b g (fun i => if r i then x else z)
    have m : ∀ z t, T.below z t → T.below (f z) (f t) := by
      intro z t d
      apply T.monotone
      intro i
      split
      · exact T.refl _
      · exact d
    refine ⟨f y,f v,h,walk_map f m (walk_reverse tail),?_⟩
    cases b
    · apply T.monotone
      intro i
      split
      · exact a
      · exact c
    · apply T.monotone
      intro i
      split
      · exact a
      · exact c
  apply strictness J
  let K := fun z => if b then H z else ¬ H z
  have upK : Upper T.below K := by
    intro z t e
    cases hb : b
    · simp only [K,H,hb,Bool.false_eq_true,ite_false,Goes]
      exact fun no ⟨p,w,s,r,d⟩ => no ⟨p,w,s,r,T.trans _ _ _ e d⟩
    · simp only [K,H,hb,ite_true,Goes]
      exact fun ⟨p,w,s,r,d⟩ => ⟨p,w,s,r,T.trans _ _ _ d e⟩
  obtain ⟨Q,fin,B,q,h⟩ := T.constant_test b u K upK
  refine ⟨Q,fin,B,q,fun g => (h g).trans ?_⟩
  have a1 := pull g
  have a2 : (W g ↔ b = false) → ¬ H (T.node b g (fun _ => u)) :=
    fun t => excludesH _ (T.forced b g t u)
  unfold K
  cases hb : b <;> simp [hb] at a1 a2 ⊢
  · exact ⟨fun n => Classical.byContradiction (fun z => n (a1 z)),a2⟩
  · exact ⟨fun p => Classical.byContradiction (fun z => a2 z p),a1⟩

theorem no_path (T : Substitutions J X) (n : ℕ) (x y : X)
    (pos : T.sign true x) (neg : T.sign false y) : ¬ Walk T.below n x y := by
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    intro w
    cases w with
    | refl => exact T.apart _ _ pos neg (Or.inl (T.refl _))
    | @step x u y k a r =>
      cases r with
      | refl => exact T.apart _ _ pos neg a
      | @step _ v _ l c tail =>
        have sh : ∀ i ≤ l+1, ∀ x y, T.sign true x → T.sign false y → ¬ Walk T.below i x y :=
          fun i le => ih i (by omega)
        rcases a with p|p <;> rcases c with q|q
        · exact sh _ le_rfl _ _ pos neg (.step (Or.inl (T.trans _ _ _ p q)) tail)
        · exact block_turn T true l sh pos neg p q tail
        · exact block_turn T false l sh pos neg p q tail
        · exact sh _ le_rfl _ _ pos neg (.step (Or.inr (T.trans _ _ _ q p)) tail)

theorem components (T : Substitutions J X) :
    ∃ P, Upper T.below P ∧ Upper T.below (fun x => ¬ P x) ∧
      (∀ x, T.sign true x → P x) ∧ (∀ x, T.sign false x → ¬ P x) := by
  let P := fun z => ∃ p n, T.sign true p ∧ Walk T.below n p z
  exact ⟨P,fun _ _ e ⟨p,n,s,w⟩ => ⟨p,n+1,s,walk_append w (Or.inl e)⟩,
    fun _ _ e h ⟨p,n,s,w⟩ => h ⟨p,n+1,s,walk_append w (Or.inr e)⟩,
    fun x s => ⟨x,0,s,.refl x⟩,fun x s ⟨p,n,l,w⟩ => no_path T n p x l s w⟩

end Index
