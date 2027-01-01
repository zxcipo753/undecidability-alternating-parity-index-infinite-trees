module
public import Index.ListedMarkers
@[expose] public section
namespace Index
variable {A D : Type} {J : Band} {U : Tree A → Prop} {V Y : Bool → Tree A → Prop}
  {C : Certificates A D V}

def baseCode (al : Listing A) (dl : Listing D) (x : FixedTable J U) : Shield al dl J (BaseOK U) :=
  trackCode al dl al Sum.inl Side.baseBits (fun _ _ _ => Iff.rfl)
    (fun _ n e => n (Or.inl e)) x

def certCode (al : Listing A) (dl : Listing D) (ok : ∀ i, FixedTable J (C.correct i)) :
    Shield al dl J (CertOK C) := by
  let track := fun i => trackCode al dl dl (fun d => Sum.inr (i,d)) (fun s => s.certBits i)
    (fun _ _ _ => Iff.rfl) (fun _ n e => n (Or.inr ⟨i,e⟩)) (ok i)
  exact fixedChange (shieldAnd (track false) (track true)) (by intro t; simp only [CertOK,Bool.forall_bool])

def mismatchCode (al : Listing A) (dl : Listing D) (J : Band) (C : Certificates A D V)
    (i : Bool) : Shield al dl J (fun s => Mismatch C s i) := by
  letI := al.eq
  letI := enumerated al
  letI := enumerated dl
  let l := bitList al dl
  exact fixedOr (clashCode al dl J) (fixedSome l (markerCode l J)
    (fun s => ∃ a b, s (.inl a) ∧ s (.inr (i,b)) ∧ a ≠ C.letter i b)
    (fun _ _ m ⟨a,b,p,q,h⟩ => ⟨a,b,m _ p,m _ q,h⟩)
    (fun s => decide (∃ a b, s (.inl a) = true ∧ s (.inr (i,b)) = true ∧ a ≠ C.letter i b))
    (fun _ => decide_eq_true_iff))

noncomputable def listedDecode (al : Listing A) (dl : Listing D) (U : Tree A → Prop)
    (C : Certificates A D V) (t : Board J) := decode U C (listedSide (bitList al dl) t)

def bottomCode (al : Listing A) (dl : Listing D) (x : FixedTable J U)
    (ok : ∀ i, FixedTable J (C.correct i)) :
    FixedTable J (fun t : Board J => listedDecode al dl U C t ≠ .bottom) := by
  refine fixedChange (fixedOr (baseCode al dl x) (certCode al dl ok)) ?_
  intro t
  unfold listedDecode
  rw [(exceptions _ _ _).1]
  tauto

def topCode (al : Listing A) (dl : Listing D) (x : FixedTable J U)
    (ok : ∀ i, FixedTable J (C.correct i)) :
    FixedTable J (fun t : Board J => listedDecode al dl U C t = .top) :=
  fixedChange (shieldAnd (baseCode al dl x) (shieldAnd (certCode al dl ok)
    (shieldAnd (mismatchCode al dl J C false) (mismatchCode al dl J C true))))
    (fun _ => (exceptions _ _ _).2.symm)

def requestCode (al : Listing A) (dl : Listing D) (x : FixedTable J U)
    (ok : ∀ i, FixedTable J (C.correct i)) (y : ∀ i, FixedTable J (Y i)) :
    (i : Request) → Shield al dl J (fun s => ask (sideFlags U C Y s) i)
  | .cert => certCode al dl ok
  | .hard i => shieldAnd (baseCode al dl x)
      (shieldAnd (certCode al dl ok) (mismatchCode al dl J C (!i)))
  | .predict i => shieldAnd (baseCode al dl x) (baseCode al dl (y i))

theorem computed_requests (al : Listing A) (dl : Listing D) (x : FixedTable J U)
    (ok : ∀ i, FixedTable J (C.correct i)) (y : ∀ i, FixedTable J (Y i))
    (cover : Covers U V Y) (dis : ∀ t, V false t → ¬ V true t) :
    Suitable (listedDecode al dl U C) (fun i => Accept (requestCode al dl x ok y i).test
      (requestCode al dl x ok y i).start) := by
  intro t m e
  have n : ¬ Clash (listedSide (bitList al dl) t) := by
    intro l
    simp [listedDecode,decode,l] at e
  simp only [(requestCode al dl x ok y _).spec,n,false_or]
  exact decode_table cover dis C _ _ e

def fiberCode (al : Listing A) (dl : Listing D) (x : FixedTable J U)
    (ok : ∀ i, FixedTable J (C.correct i)) (z : Value) :
    Presentation (fun t : Board J => listedDecode al dl U C t = z) := by
  let clean := negatePresentation (forgetBand (clashCode al dl J))
  let b := forgetBand (baseCode al dl x)
  let c := forgetBand (certCode al dl ok)
  let m := fun i => forgetBand (mismatchCode al dl J C i)
  cases z with
  | bottom =>
    exact rephrase (negatePresentation (forgetBand (bottomCode al dl x ok)))
      (by intro t; simp)
  | top => exact forgetBand (topCode al dl x ok)
  | letter a =>
    cases a with
    | free =>
      exact rephrase (conjoin clean (conjoin b (negatePresentation c)))
        (by intro t; unfold listedDecode decode; split_ifs <;> simp_all)
    | stop =>
      exact rephrase (conjoin clean (conjoin (negatePresentation b) c))
        (by intro t; unfold listedDecode decode; split_ifs <;> simp_all)
    | force i =>
      cases i
      · exact rephrase (conjoin clean (conjoin b (conjoin c
          (conjoin (m true) (negatePresentation (m false))))))
          (by intro t; unfold listedDecode decode; split_ifs <;> simp_all)
      · exact rephrase (conjoin clean (conjoin b (conjoin c (negatePresentation (m true)))))
          (by intro t; unfold listedDecode decode; split_ifs <;> simp_all)

end Index
