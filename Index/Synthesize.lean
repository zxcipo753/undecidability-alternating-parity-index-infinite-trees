module
public import Index.NptaPrograms
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {X I A : Type} [Primcodable X] {ι : I → X}

theorem choose_number {b : X → ℕ → Bool} (h : Primrec₂ b) (yes : ∀ x, ∃ k, b x k = true) :
    ∃ f : X → ℕ, Computable f ∧ ∀ x, b x (f x) = true := by
  have c : ComputablePred (fun x : X × ℕ => b x.1 x.2 = true) :=
    ComputablePred.computable_iff.mpr ⟨_,h.to_comp,rfl⟩
  exact ⟨_,Computable.find c yes,fun x => Nat.find_spec (yes x)⟩

theorem choose_on {f : I → ℕ → Bool} {v : X → Bool} (hv : Primrec v)
    (im : ∀ x, v x = true ↔ ∃ i, ι i = x)
    (h : Known (fun z : I × ℕ => (ι z.1,z.2)) (fun z => f z.1 z.2))
    (yes : ∀ i, ∃ k, f i k = true) :
    ∃ u : X → ℕ, Computable u ∧ ∀ i, f i (u (ι i)) = true := by
  obtain ⟨g,hg,e⟩ := h
  let t := fun x n => !v x || g (x,n)
  have k : Primrec₂ t := (Primrec.or.comp (Primrec.not.comp (hv.comp .fst)) hg).to₂
  have ok : ∀ x, ∃ n, t x n = true := by
    intro x
    by_cases a : v x = true
    · obtain ⟨i,rfl⟩ := (im x).mp a
      obtain ⟨n,y⟩ := yes i
      have m : g (ι i,n) = true := (e (i,n)).trans y
      exact ⟨n,by simp [t,m]⟩
    · exact ⟨0,by simp [t,a]⟩
  obtain ⟨u,c,y⟩ := choose_number k ok
  refine ⟨u,c,fun i => (e (i,u (ι i))).symm.trans ?_⟩
  have vi := (im _).mpr ⟨i,rfl⟩
  simpa only [t,vi,Bool.not_true,Bool.false_or] using y (ι i)

def validTable (k : ℕ) :=
  let t := (Encodable.decode k : Option TapeCode).getD (0,0,0,0,[])
  decide (2 ≤ t.2.1) && decide (0 < t.2.2.1)

theorem validTable_rec : Primrec validTable := by
  change Primrec (fun k => validTable k)
  unfold validTable
  dsimp only
  program

theorem validTable_eq (al : Listing A) (k : ℕ) :
    validTable k = (readNumber al k).isSome := by
  unfold validTable readNumber
  cases Encodable.decode (α := TapeCode) k with
  | none => rfl
  | some t =>
    rcases t with ⟨j,w,m,q,v⟩
    simp only [Option.getD_some,Option.bind_some,restore]
    split <;> simp_all

variable {al : Listing A} {a : A} {L : I → Tree A → Prop} {x : ∀ i, Presentation (L i)}

theorem synthesize {v : X → Bool} (hv : Primrec v) (im : ∀ z, v z = true ↔ ∃ i, ι i = z)
    (h : Observed al a ι x) :
    ∃ u : X → ℕ, Computable u ∧ ∀ i, (∃ t, readNumber al (u (ι i)) = some t) ∧
      meaningOf al (u (ι i)) = L i := by
  let κ := fun z : I × ℕ => (ι z.1,z.2)
  have p : Observed al a κ (fun z => x z.1) :=
    observed_pull h Prod.fst ⟨_,.fst,fun _ => rfl⟩
  have q : Observed al a κ (fun z => decodeTable al z.2) :=
    observed_pull (observed_number al a (Primrec.id (α := ℕ))) Prod.snd ⟨_,.snd,fun _ => rfl⟩
  let f := fun i n => validTable n && sameLanguage al (x i) (decodeTable al n)
  have hf : Known κ (fun z => f z.1 z.2) :=
    known_and ⟨_,validTable_rec.comp .snd,fun _ => rfl⟩ (same_rec p q)
  have ok : ∀ i n, f i n = true ↔
      (∃ t, readNumber al n = some t) ∧ meaningOf al n = L i := by
    intro i n
    simp only [f,Bool.and_eq_true,validTable_eq al,same_language,Option.isSome_iff_exists]
    exact and_congr_right fun _ => ⟨fun e => funext fun t => propext (e t).symm,
      fun e t => by rw [e]⟩
  have yes : ∀ i, ∃ n, f i n = true := fun i => ⟨_,(ok i _).mpr
    ⟨⟨_,read_number al (x i)⟩,meaning_number al (x i)⟩⟩
  obtain ⟨u,c,e⟩ := choose_on hv im hf yes
  exact ⟨u,c,fun i => (ok i _).mp (e i)⟩

theorem compile_family {T : X → Tree A → Prop} {p : ∀ z, Presentation (T z)}
    (h : Observed al a id p) :
    ∃ f : X → ℕ, Computable f ∧ ∀ z, (∃ t, readNumber al (f z) = some t) ∧
      meaningOf al (f z) = T z :=
  synthesize (.const true) (fun z => ⟨fun _ => ⟨z,rfl⟩,fun _ => rfl⟩) h

theorem complement_codes (al : Listing A) [Nonempty A] :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, (∃ t, readNumber al (f n) = some t) ∧
      meaningOf al (f n) = fun t => ¬ meaningOf al n t := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact compile_family (observed_neg (observed_number al a .id))

theorem index_to_separation (al : Listing A) [Nonempty A] (J : Band) :
    ∃ f : ℕ → Duo, Computable f ∧
      (∀ n t, meaningOf al (f n).1 t → ¬ meaningOf al (f n).2 t) ∧
      ∀ n, Recognizes J (meaningOf al n) ↔ SeparationProblem al J (f n) := by
  obtain ⟨g,c,h⟩ := complement_codes al
  refine ⟨fun n => (n,g n),Computable.id.pair c,?_,?_⟩
  · intro n t
    simp [(h n).2]
  intro n
  simp only [SeparationProblem,(h n).2]
  constructor
  · exact fun y => ⟨_,y,fun _ => id,fun _ => id⟩
  · rintro ⟨L,k,s,t⟩
    exact iff_language k fun u => ⟨fun l => Classical.byContradiction fun v => t u v l,s u⟩

theorem separation_lower (al : Listing A) [Nonempty A] (J : Band) :
    (fun n => Recognizes J (meaningOf al n)) ≤₀ SeparationProblem al J := by
  obtain ⟨f,h,_,e⟩ := index_to_separation al J
  exact ⟨f,h,e⟩

end Effective
end Index
