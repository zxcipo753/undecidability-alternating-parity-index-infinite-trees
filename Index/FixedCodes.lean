module
public import Index.TermPrograms
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {A I X : Type} [Primcodable X] {L : Tree A → Prop} {K : Band}

def sized (x : Presentation L) (h : x.band = K) : FixedTable K L := by
  subst K
  exact ⟨_,x.states,x.test,x.table,x.start,x.spec⟩

theorem forget_sized (x : Presentation L) (h : x.band = K) :
    forgetBand (sized x h) = x := by subst K; rfl

def fits (K : Band) (d : Raw) := decide (d.2.1 = K.lo) && decide (d.2.2.1 = K.width)
def hasBand (al : Listing A) (K : Band) (n : ℕ) := fits K (tableData (alphabet al) n)

theorem hasBand_rec (al : Listing A) (K : Band) : Primrec (hasBand al K) := by
  have p : Primrec (fits K) := by
    change Primrec (fun r => fits K r)
    unfold fits
    program
  exact p.comp (table_rec _)

theorem hasBand_iff (al : Listing A) (a : A) (K : Band) (n : ℕ) :
    hasBand al K n = true ↔ (decodeTable al n).band = K := by
  suffices ∀ (r : Raw) (x : Presentation (meaningOf al n)), shape r = sizeOfTest x →
      (fits K r = true ↔ x.band = K) from this _ _ (table_reflects al a n).1
  rintro ⟨q,j,w,p,l⟩ ⟨⟨lo,width,ok⟩,s,t,u,v,m,h⟩ e
  simp only [shape,sizeOfTest,Prod.mk.injEq] at e
  obtain ⟨_,rfl,rfl⟩ := e
  cases K
  simp [fits]

theorem number_band (al : Listing A) (x : Presentation L) :
    hasBand al x.band (number al x) = true := by
  unfold hasBand
  rw [parse_ok,read_number]
  simp only [trialData,fits,flatten,decide_true,Bool.and_self]

def normalize (al : Listing A) (K : Band) (n : ℕ) :=
  bif hasBand al K n then n else
    number al (forgetBand (rootCheck K (fun _ : A => False)))

theorem normalize_rec (al : Listing A) (K : Band) : Primrec (normalize al K) :=
  (hasBand_rec al K).cond .id (.const _)

theorem normalize_ok (al : Listing A) (a : A) (K : Band) (n : ℕ) :
    (decodeTable al (normalize al K n)).band = K := by
  rw [← hasBand_iff al a]
  unfold normalize
  cases e : hasBand al K n with
  | true => exact e
  | false => exact number_band al (forgetBand (rootCheck K (fun _ : A => False)))

def fixedLang (al : Listing A) (K : Band) (n : ℕ) := meaningOf al (normalize al K n)
def fixedCode (al : Listing A) (a : A) (K : Band) (n : ℕ) : FixedTable K (fixedLang al K n) :=
  sized _ (normalize_ok al a K n)

theorem fixed_number (al : Listing A) (x : FixedTable K L) :
    fixedLang al K (number al (forgetBand x)) = L := by
  unfold fixedLang normalize
  have e : hasBand al K (number al (forgetBand x)) = true := number_band al (forgetBand x)
  rw [e,Bool.cond_true,meaning_number]

theorem fixed_observed (al : Listing A) (a : A) (K : Band) {f : X → ℕ} (h : Primrec f) :
    Observed al a id (fun z => forgetBand (fixedCode al a K (f z))) := by
  have q : ∀ i, forgetBand (fixedCode al a K (f i)) = decodeTable al (normalize al K (f i)) :=
    fun i => forget_sized _ (normalize_ok al a K (f i))
  have eq := funext q
  rw [eq]
  exact observed_number al a ((normalize_rec al K).comp h)

end Effective
end Index
