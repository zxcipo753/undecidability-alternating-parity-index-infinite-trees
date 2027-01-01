module
public import Index.Synthesize
@[expose] public section
namespace Index
namespace Effective
open Compile

def AlternatingIndex (J : Band) (n : ℕ) := Recognizes J (meaningOf listBool n)

def validInput (n : ℕ) := valid (readFields n)
theorem validInput_rec : Primrec validInput := valid_rec.comp readFields_rec

def ValidCode := {p : ℕ × InputCode // readInput p.1 = some p.2}
def inputId (p : ValidCode) := p.val.1
def current (p : ValidCode) := p.val.2

theorem valid_image (n : ℕ) : validInput n = true ↔ ∃ i, inputId i = n := by
  rw [validInput,read_valid,Option.isSome_iff_exists]
  exact ⟨fun ⟨d,e⟩ => ⟨⟨(n,d),e⟩,rfl⟩,by rintro ⟨p,rfl⟩; exact ⟨_,p.property⟩⟩

theorem observed_nd :
    Observed listBool false inputId (fun i => inputPresentation (current i)) := by
  have k : Known inputId (fun u => ndData (current u)) :=
    ⟨_,rawFields_rec.comp readFields_rec,fun u => read_fields u.property⟩
  exact from_data equal_rec k (fun i => nd_reflects (current i))

theorem to_alternating :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n d, readInput n = some d →
      (∃ t, readNumber listBool (f n) = some t) ∧ meaningOf listBool (f n) = inputLanguage d := by
  obtain ⟨f,h,e⟩ := synthesize validInput_rec valid_image observed_nd
  exact ⟨f,h,fun n d a => e ⟨(n,d),a⟩⟩

def agreeND (n k : ℕ) :=
  ∃ d, readInput k = some d ∧ meaningOf listBool n = inputLanguage d

def equivalentCodes (p : Duo) :=
  sameLanguage listBool (decodeTable listBool p.1) (decodeTable listBool p.2)

theorem equivalent_rec : Primrec equivalentCodes :=
  known_rec (same_rec (observed_number _ false .fst) (observed_number _ false .snd))

theorem equivalent_iff (p : Duo) : equivalentCodes p = true ↔
    meaningOf listBool p.1 = meaningOf listBool p.2 := by
  rw [equivalentCodes,same_language]
  exact ⟨fun h => funext fun t => propext (h t),fun h t => by rw [h]⟩

theorem agreeND_decidable : ComputablePred (fun p : Duo => agreeND p.1 p.2) := by
  obtain ⟨f,h,e⟩ := to_alternating
  let t := fun z : Duo => validInput z.2 && equivalentCodes (z.1,f z.2)
  have c : Computable t := Primrec.and.to_comp.comp (validInput_rec.to_comp.comp .snd)
    (equivalent_rec.to_comp.comp (Computable.fst.pair (h.comp .snd)))
  refine ComputablePred.computable_iff.mpr ⟨t,c,funext ?_⟩
  rintro ⟨n,k⟩
  apply propext
  simp only [agreeND,t,validInput,read_valid,Bool.and_eq_true,equivalent_iff]
  cases v : readInput k with
  | none => simp
  | some d =>
    simp only [Option.some.injEq,exists_eq_left',Option.isSome_some,true_and,(e k d v).2]


theorem to_nondeterministic :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, agreeND n (f n) := by
  classical
  have all : ∀ n, ∃ k, agreeND n k := by
    intro n
    let x := decodeTable listBool n
    let d := compileInput x.states x.table x.start
    exact ⟨_,d,number_roundtrip d,funext fun t => propext
      ((x.spec t).symm.trans (compile_input x.states x.table x.start t).symm)⟩
  exact ⟨_,Computable.find agreeND_decidable all,fun n => Nat.find_spec (all n)⟩

theorem binary_counterexample (J : Band) : ∃ n, ¬ AlternatingIndex J n := by
  let s := listing (Letter (up J))
  let x := forgetBand (binaryTable s (pad (up J)) (fixedGame (up J)))
  refine ⟨number listBool x,?_⟩
  unfold AlternatingIndex
  rw [meaning_number]
  exact fun h => strictness J ((binary_exact s _ _ J).mp h)

theorem index_equiv (J : Band) : ManyOneEquiv (NumericalIndex J) (AlternatingIndex J) := by
  constructor
  · obtain ⟨f,c,e⟩ := to_alternating
    obtain ⟨n,no⟩ := binary_counterexample J
    refine ⟨_,validInput_rec.to_comp.cond c (.const n),fun k => ?_⟩
    rw [validInput,read_valid]
    unfold NumericalIndex
    cases v : readInput k with
    | none => simp [no]
    | some d => simp [AlternatingIndex,(e k d v).2]
  · obtain ⟨f,c,e⟩ := to_nondeterministic
    refine ⟨f,c,fun k => ?_⟩
    obtain ⟨d,r,m⟩ := e k
    simp [NumericalIndex,AlternatingIndex,r,m]

theorem npta_to_separation (J : Band) : NumericalIndex J ≤₀ SeparationProblem listBool J :=
  (index_equiv J).1.trans (separation_lower listBool J)

end Effective
end Index
