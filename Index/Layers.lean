module
public import Index.Nondeterministic
public import Mathlib.Order.KonigLemma
@[expose] public section
namespace Index

variable {Q : Type}

-- The predecessor need not be unique. Choosing one for each state
-- gives an inverse system of nonempty finite levels.
theorem finite_layers [Fintype Q] (W : ℕ → Q → Prop) (E : ℕ → Q → Q → Prop)
    (ne : ∀ i, ∃ q, W i q)
    (prev : ∀ i y, W (i+1) y → ∃ x, W i x ∧ E i x y) :
    ∃ f : ℕ → Q, (∀ i, W i (f i)) ∧ ∀ i, E i (f i) (f (i+1)) := by
  classical
  let X := fun i => Subtype (W i)
  have : ∀ i, Nonempty (X i) := fun i => (ne i).elim fun x h => ⟨⟨x,h⟩⟩
  have : ∀ i, Finite (X i) := fun i => inferInstanceAs (Finite (Subtype (W i)))
  have step : ∀ i (y : X (i+1)), ∃ x : X i, E i x y := by
    intro i y
    obtain ⟨x,h,e⟩ := prev i y y.property
    exact ⟨⟨x,h⟩,e⟩
  choose g ok using step
  let proj := fun {i j : ℕ} (h : i ≤ j) (a : X j) =>
    Nat.decreasingInduction (motive := fun k _ => X k) (fun k _ => g k) a h
  have refl : ∀ ⦃i⦄ (a : X i), proj le_rfl a = a :=
    fun _ _ => Nat.decreasingInduction_self _ _
  have trans : ∀ ⦃i j k⦄ (h : i ≤ j) (l : j ≤ k) (a : X k),
      proj h (proj l a) = proj (h.trans l) a :=
    fun _ _ _ h l a => (Nat.decreasingInduction_trans (motive := fun k _ => X k)
      h l (fun k _ => g k) a).symm
  obtain ⟨f,spec⟩ := exists_seq_forall_proj_of_forall_finite (α := X) (@proj)
    refl trans (fun i _ => Set.toFinite _)
  refine ⟨fun i => f i,fun i => (f i).property,fun i => ?_⟩
  have key : g i (f (i+1)) = f i := by
    have eq := spec (Nat.le_succ i)
    unfold proj at eq
    rw [Nat.decreasingInduction_succ _ _ le_rfl,Nat.decreasingInduction_self] at eq
    exact eq
  dsimp only
  rw [← key]
  exact ok _ _

end Index
