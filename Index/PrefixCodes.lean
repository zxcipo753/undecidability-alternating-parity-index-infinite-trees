module
public import Index.FixedOps
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {J : Band} {G : Type} [Listable G]

def PrefixLang (J : Band) (w : List (Sym G)) (T : List (Sym G) → Prop) (t : Board J) :=
  ∃ z, T z ∧ Compile.Spine J (w ++ z) t

def letterStep (J : Band) (z : Sym G) (L : Board J → Prop) (t : Board J) :=
  (t [] = pad J ∧ Compile.ExactSide J z (subtree t [true])) ∧ L (subtree t [false])

theorem prepend (J : Band) (z : Sym G) (w : List (Sym G)) (T : List (Sym G) → Prop) :
    PrefixLang J (z :: w) T = letterStep J z (PrefixLang J w T) := by
  funext t
  apply propext
  constructor
  · rintro ⟨v,h,p⟩
    cases p with
    | cons g e u =>
      refine ⟨⟨rfl,g,e,join_parts.2.2⟩,v,h,?_⟩
      rw [join_parts.2.1]
      exact u
  · rintro ⟨⟨a,g,e,r⟩,v,h,u⟩
    have eq := join_rebuild t
    rw [a,r] at eq
    exact ⟨v,h,eq ▸ Compile.Spine.cons (z := z) g e u⟩

theorem step_code (J : Band) (z : Sym G) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, boardLang J (f n) = letterStep J z (boardLang J n) := by
  let x := fixedAnd (rootCheck (larger J) (· = pad J)) (fixedNext (Compile.exactSideCode J z) true)
  have h := constant_table (X := ℕ) (boards J) (pad J) (forgetBand x)
  have k := next_fixed (boardCode J) (fixed_observed (boards J) (pad J) (larger J) .id) false
  exact fixed_synthesis _ (and_fixed (fun _ => x) _ h k)

theorem union_code (J : Band) :
    ∃ f : Duo → ℕ, Computable f ∧
      ∀ p, boardLang J (f p) = fun t => boardLang J p.1 t ∨ boardLang J p.2 t := by
  have h := fixed_observed (boards J) (pad J) (larger J) (f := fun z : Duo => z.1) .fst
  have k := fixed_observed (boards J) (pad J) (larger J) (f := fun z : Duo => z.2) .snd
  exact fixed_synthesis _ (or_fixed _ _ h k)

theorem empty_code (J : Band) (T : List (Sym G) → Prop)
    (p : Plan (fun P => ∃ x, T x ∧ P x)) :
    ∃ k, boardLang J k = PrefixLang J [] T := by
  refine ⟨number (boards J) (forgetBand (wordCode J p)),?_⟩
  unfold boardLang
  rw [fixed_number]
  rfl

theorem repeat_code (J : Band) (z : Sym G) (T : List (Sym G) → Prop)
    (p : Plan (fun P => ∃ x, T x ∧ P x)) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ n, boardLang J (f n) = PrefixLang J (List.replicate n z) T := by
  obtain ⟨g,c,e⟩ := step_code J z
  obtain ⟨init,base⟩ := empty_code J T p
  let f : ℕ → ℕ := Nat.rec init (fun _ i => g i)
  have step : Computable₂ (fun (_ : ℕ) (u : ℕ × ℕ) => g u.2) :=
    (c.comp (Computable.snd.comp .snd)).to₂
  refine ⟨f,Computable.nat_rec .id (.const init) step,fun n => ?_⟩
  induction n with
  | zero => exact base
  | succ n ih =>
    change boardLang J (g (f n)) = _
    rw [e,ih,List.replicate_succ,prepend]

theorem prefix_code (J : Band) (w : List (Sym G)) (z : Sym G) (T : List (Sym G) → Prop)
    (p : Plan (fun P => ∃ x, T x ∧ P x)) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ n, boardLang J (f n) = PrefixLang J (w ++ List.replicate n z) T := by
  induction w with
  | nil => exact repeat_code J z T p
  | cons a w ih =>
    obtain ⟨f,h,k⟩ := ih
    obtain ⟨g,c,e⟩ := step_code J a
    exact ⟨_,c.comp h,fun n => by simp only [e,k,List.cons_append,prepend]⟩

end Effective
end Index
