module
public import Index.MuValidation
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 1200000
variable {J : Band} {A V : Type}

variable (al : Listing A) (R : A → A → Prop)

theorem node_size (j a b : ℕ) : j + (a + b) ≤ node j a b := by
  change _ ≤ Nat.pair j (Nat.pair a b)
  exact (Nat.add_le_add_left (Nat.add_le_pair a b) _).trans (Nat.add_le_pair _ _)

theorem bounded (p : Mu J Unit A V) (e : V → ℕ) :
    write al R e p ∈ stage al R J ((write al R e p).1+1) := by
  induction p with
  | atom f => exact (stage_step _ _ _ _).mpr (.inr (.inl ⟨f,rfl⟩))
  | var v =>
    rw [write,stage_step]
    exact .inr (.inr (.inl ⟨e v,by have h := node_size 1 (e v) 0; unfold ref; simp; omega,rfl⟩))
  | conj p q i j | disj p q i j =>
    rw [write,stage_step]
    refine .inr (.inr (.inr (.inl ⟨_,stage_lift _ _ (i e) ?_,_,stage_lift _ _ (j e) ?_,?_⟩)))
    all_goals first | exact .inl rfl | exact .inr rfl |
      (simp only [fork]; apply le_trans _ (node_size _ _ _); omega)
  | dia _ p i | box _ p i =>
    rw [write,stage_step]
    refine .inr (.inr (.inr (.inr (.inl ⟨_,stage_lift _ _ (i e) ?_,?_⟩))))
    all_goals first | exact .inl rfl | exact .inr rfl |
      (simp only [unary]; apply le_trans _ (node_size _ _ _); omega)
  | bind c p i =>
    rw [write,stage_step]
    refine .inr (.inr (.inr (.inr (.inr ⟨_,c.isLt,_,stage_lift _ _ (i (names e)) ?_,rfl⟩))))
    simp only [capture]
    apply le_trans _ (node_size _ _ _)
    omega

noncomputable def check (J : Band) (b : Bool) (k : ℕ) :=
  (candidates al R J b (k+1)).contains k

theorem check_rec (J : Band) (b : Bool) : Primrec (check al R J b) :=
  hasP ((candidates_rec _ _ _ _).comp (addP .id (.const 1))) .id

theorem checked (J : Band) (b : Bool) (k : ℕ) :
    check al R J b k = true ↔
      ∃ p : Mu J Unit A Empty, number al R p = k ∧ p.ranked Empty.elim ∧
        (b = true → p.positive R) := by
  rw [check,List.contains_iff_mem,exact_list]
  constructor
  · rintro ⟨p,e,_,w⟩
    exact ⟨p,e,w⟩
  · rintro ⟨p,rfl,w⟩
    exact ⟨p,rfl,bounded _ _ _ _,w⟩

theorem syntax_decidable (J : Band) (b : Bool) :
    ComputablePred (fun k => ∃ p : Mu J Unit A Empty,
      number al R p = k ∧ p.ranked Empty.elim ∧ (b = true → p.positive R)) :=
  ComputablePred.computable_iff.mpr ⟨_,(check_rec al R J b).to_comp,
    funext fun k => propext (checked al R J b k).symm⟩

end SyntaxCode
end Index
