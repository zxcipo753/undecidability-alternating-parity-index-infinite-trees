module
public import Index.NumericDecoder
@[expose] public section
namespace Index
namespace Effective
open Compile

def AtBand (K : Band) (j : ℕ) :=
  ∃ d, readNumber listBool j = some d ∧ d.band = K

theorem at_band (K : Band) (j : ℕ) :
    (validTable j && hasBand listBool K j) = true ↔ AtBand K j := by
  unfold hasBand AtBand
  rw [validTable_eq listBool,parse_ok]
  cases readNumber listBool j with
  | none => simp
  | some d =>
    rcases d with ⟨⟨_,_,_⟩,_,_,_⟩
    cases K
    simp [fits,trialData]
    exact and_congr decide_eq_true_iff decide_eq_true_iff

def matchBand (K : Band) (n j : ℕ) :=
  (validTable j && hasBand listBool K j) && equivalentCodes (n,j)

theorem match_rec (K : Band) : Primrec₂ (matchBand K) :=
  (Primrec.and.comp (Primrec.and.comp (validTable_rec.comp .snd)
    ((hasBand_rec listBool K).comp .snd)) equivalent_rec).to₂

theorem match_spec (K : Band) (n j : ℕ) :
    matchBand K n j = true ↔ AtBand K j ∧ meaningOf listBool n = meaningOf listBool j := by
  rw [matchBand,Bool.and_eq_true,at_band,equivalent_iff]

theorem match_exists (K : Band) (n : ℕ) :
    (∃ j, matchBand K n j = true) ↔ AlternatingIndex K n := by
  simp only [match_spec,AlternatingIndex]
  constructor
  · rintro ⟨j,⟨d,h,rfl⟩,e⟩
    rw [e]
    let x := asPresentation listBool d
    have t : meaningOf listBool j = language listBool d := by
      funext u; simp [meaningOf,h]
    rw [t]
    exact fixed_language (sized x rfl)
  · intro h
    obtain ⟨x⟩ := fixed_available h
    exact ⟨number listBool (forgetBand x),⟨_,read_number _ _,rfl⟩,(meaning_number _ _).symm⟩

def seek (K : Band) (n : ℕ) := Nat.rfind (fun j => Part.some (matchBand K n j))

theorem seek_partrec (K : Band) : Partrec (seek K) :=
  Partrec.rfind (match_rec K).to_comp.partrec.to₂

theorem seek_dom (K : Band) (n : ℕ) : (seek K n).Dom ↔ AlternatingIndex K n :=
  (Nat.rfind_dom (p := fun j => Part.some (matchBand K n j))).trans
    (by simpa using match_exists K n)

theorem seek_sound {K : Band} {n j : ℕ} (h : j ∈ seek K n) :
    AtBand K j ∧ meaningOf listBool n = meaningOf listBool j :=
  (match_spec K n j).mp (by simpa using Nat.rfind_spec h)

theorem synthesize_band {K : Band} {f : ℕ → ℕ} (c : Computable f)
    (h : ∀ i, AlternatingIndex K (f i)) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ i, AtBand K (g i) ∧ meaningOf listBool (f i) = meaningOf listBool (g i) := by
  have q : ComputablePred (fun z : Duo => matchBand K (f z.1) z.2 = true) :=
    ComputablePred.computable_iff.mpr ⟨_,(match_rec K).to_comp.comp (c.comp .fst) .snd,rfl⟩
  have ex : ∀ i, ∃ j, matchBand K (f i) j = true := fun i => (match_exists _ _).mpr (h i)
  exact ⟨_,Computable.find q ex,fun i => (match_spec _ _ _).mp (Nat.find_spec (ex i))⟩

theorem synthesize_pair {J : Band} {f : ℕ → ℕ} (c : Computable f)
    (h : ∀ i, AlternatingIndex (larger J) (f i) ∧ AlternatingIndex (larger (up J)) (f i)) :
    ∃ g : ℕ → Duo, Computable g ∧ ∀ i,
      AtBand (larger J) (g i).1 ∧ AtBand (larger (up J)) (g i).2 ∧
      meaningOf listBool (f i) = meaningOf listBool (g i).1 ∧
      meaningOf listBool (f i) = meaningOf listBool (g i).2 := by
  obtain ⟨a,u,r⟩ := synthesize_band c (fun i => (h i).1)
  obtain ⟨b,v,s⟩ := synthesize_band c (fun i => (h i).2)
  exact ⟨_,u.pair v,fun i => ⟨(r i).1,(s i).1,(r i).2,(s i).2⟩⟩

theorem two_widths {J : Band} {n : ℕ} (a : AtBand (larger J) n)
    (b : ¬ AlternatingIndex (up J) n) :
    (Minimum (meaningOf listBool n) J.width ↔ AlternatingIndex J n) ∧
    (Minimum (meaningOf listBool n) (J.width+1) ↔ ¬ AlternatingIndex J n) := by
  have high := count_bound ((match_exists (larger J) n).mp
    ⟨n,(match_spec _ _ _).mpr ⟨a,rfl⟩⟩)
  have low : ∀ m < J.width, ¬ AtMost (meaningOf listBool n) m := fun _ l p => b (fewer p l)
  have fit : AtMost (meaningOf listBool n) J.width ↔ AlternatingIndex J n :=
    ⟨fun p => (either_band (J := J) p).resolve_right b,fun h => count_bound h⟩
  refine ⟨⟨fun m => fit.mp m.1,fun t => ⟨fit.mpr t,low⟩⟩,
    ⟨fun m t => m.2 _ (Nat.lt_succ_self _) (fit.mpr t),fun r => ⟨high,?_⟩⟩⟩
  intro i lt t
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|l
  · exact r (fit.mp t)
  · exact low _ l t

end Effective
end Index
