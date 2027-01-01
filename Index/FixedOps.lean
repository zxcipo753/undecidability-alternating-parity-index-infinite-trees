module
public import Index.SignedReduction
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {X A : Type} [Primcodable X] {K : Band} {al : Listing A} {a : A}
  {L N : X → Tree A → Prop}

theorem fixed_synthesis (x : ∀ i, FixedTable K (L i))
    (h : Observed al a id (fun i => forgetBand (x i))) :
    ∃ u : X → ℕ, Computable u ∧ ∀ i, fixedLang al K (u i) = L i := by
  have p := observed_pull h (Prod.fst : X × ℕ → X) (κ := id) ⟨_,.fst,fun _ => rfl⟩
  have q := fixed_observed al a K (f := fun z : X × ℕ => z.2) .snd
  let f := fun i n => sameLanguage al (forgetBand (x i)) (forgetBand (fixedCode al a K n))
  have hf : Primrec₂ f := (known_rec (same_rec p q)).to₂
  have ok : ∀ i n, f i n = true ↔ fixedLang al K n = L i := by
    intro i n
    simp only [f,same_language]
    exact ⟨fun e => funext fun t => propext (e t).symm,fun e t => by rw [e]⟩
  obtain ⟨u,c,e⟩ := choose_number hf (fun i => ⟨_,(ok i _).mpr (fixed_number al (x i))⟩)
  exact ⟨u,c,fun i => (ok i _).mp (e i)⟩

theorem constant_table {T : Tree A → Prop} (al : Listing A) (a : A) (x : Presentation T) :
    Observed al a (id : X → X) (fun _ => x) := by
  obtain ⟨b,c,e⟩ := (observed_number al a (f := fun _ : X => number al x) (.const _)).2
  exact ⟨⟨_,.const _,fun _ => rfl⟩,b,c,fun i g => by simpa only [meaning_number] using e i g⟩

theorem join_size {P : Bool → Tree A → Prop} (x : ∀ b, FixedTable K (P b)) (b : Bool) :
    count (fixedJoin b x).states = count (x false).states + count (x true).states + 1 := by
  let S := fun i => (x i).State
  let _ : ∀ i, Fintype (S i) := fun i => enumerated (x i).states
  let e : Sigma S ≃ (S false ⊕ S true) :=
    ⟨fun z => match z with
      | ⟨false,q⟩ => .inl q
      | ⟨true,q⟩ => .inr q,
      Sum.elim (Sigma.mk false) (Sigma.mk true),
      by rintro ⟨_|_,q⟩ <;> rfl,by rintro (q|q) <;> rfl⟩
  have t : Fintype.card (Sigma S) = Fintype.card (S false) + Fintype.card (S true) :=
    (Fintype.card_congr e).trans Fintype.card_sum
  change count (listBranch (X := S) (fun i => (x i).states)) = _
  let _ := enumerated (x false).states
  let _ := enumerated (x true).states
  simp only [count_eq,SumQ,Fintype.card_option,t]
  rfl

theorem pair_size {P R : Tree A → Prop} (x : FixedTable K P) (y : FixedTable K R) (b : Bool) :
    count (fixedPair b x y).states = count x.states + count y.states + 1 := by
  unfold fixedPair
  rw [join_size]

variable (x : ∀ i, FixedTable K (L i)) (y : ∀ i, FixedTable K (N i))

theorem pair_shape (h : Observed al a id (fun i => forgetBand (x i)))
    (k : Observed al a id (fun i => forgetBand (y i))) (b : Bool) :
    Known id (fun i => sizeOfTest (forgetBand (fixedPair b (x i) (y i)))) := by
  have p : Primrec (fun s : Shape × Shape => (s.1.1 + s.2.1 + 1,K.lo,K.width)) := by program
  obtain ⟨f,c,e⟩ := known_map (known_pair h.1 k.1) p
  exact ⟨f,c,fun i => by rw [e]; simp only [sizeOfTest,forgetBand,pair_size]⟩

theorem and_fixed (h : Observed al a id (fun i => forgetBand (x i)))
    (k : Observed al a id (fun i => forgetBand (y i))) :
    Observed al a id (fun i => forgetBand (fixedAnd (x i) (y i))) :=
  ⟨pair_shape x y h k false,(observed_and h k).2⟩

theorem or_fixed (h : Observed al a id (fun i => forgetBand (x i)))
    (k : Observed al a id (fun i => forgetBand (y i))) :
    Observed al a id (fun i => forgetBand (fixedOr (x i) (y i))) :=
  ⟨pair_shape x y h k true,(observed_or h k).2⟩

def branch (d : Bool) (g : Graph) := reroot g (nextWorld g (firstWorld g) d).val

theorem branch_rec (d : Bool) : Primrec (branch d) := by
  change Primrec (fun g => reroot g (nextId g (g.2.1 % (g.1+1)) d))
  unfold reroot nextId
  program

theorem branch_exact (al : Listing A) (a : A) (d : Bool) (g : Graph) :
    subtree (unfoldGraph al a g) [d] = unfoldGraph al a (branch d g) := by
  have eq : firstWorld (branch d g) = nextWorld g (firstWorld g) d := bounded_index _ _
  funext u
  unfold subtree unfoldGraph
  rw [eq]
  suffices sprout (firstWorld g) (fun _ => nextWorld g) (u ++ [d]) =
      sprout (nextWorld g (firstWorld g) d) (fun _ => nextWorld g) u from
    congrArg (label al a g) this
  induction u with
  | nil => rfl
  | cons b u ih => simp only [List.cons_append,sprout,ih]

theorem next_fixed (h : Observed al a id (fun i => forgetBand (x i))) (d : Bool) :
    Observed al a id (fun i => forgetBand (fixedNext (x i) d)) := by
  have p : Primrec (fun s : Shape => (s.1+1,K.lo,K.width)) := by program
  obtain ⟨f,c,e⟩ := known_map h.1 p
  obtain ⟨b,r,s⟩ := h.2
  refine ⟨⟨f,c,fun i => ?_⟩,fun i g => b i (branch d g),
    (r.comp .fst ((branch_rec d).comp .snd)).to₂,fun i g => by simp only [s,branch_exact]⟩
  rw [e]
  let _ := enumerated (x i).states
  change (count (x i).states+1,K.lo,K.width) = (count (listOption (x i).states),K.lo,K.width)
  simp only [count_eq,Fintype.card_option]

end Effective
end Index
