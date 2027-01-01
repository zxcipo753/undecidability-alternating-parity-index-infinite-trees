module
public import Index.Forecasts
public import Index.Sections
@[expose] public section
namespace Index
open Mark
open scoped Classical
variable {A D : Type} {J : Band}

abbrev Bits (A : Type) := Tree (A → Prop)
def Full (s : Bits A) (x : Tree A) := ∀ u, s u (x u)
def Collision (s : Bits A) := ∃ u a b, s u a ∧ s u b ∧ a ≠ b
def exactTrack (x : Tree A) : Bits A := fun u a => x u = a
def blank (A : Type) : Bits A := fun _ _ => False

theorem unique_track {s : Bits A} {x : Tree A} (n : ¬ Collision s) (l : Full s x)
    (u : Addr) (a : A) : s u a ↔ a = x u :=
  ⟨fun h => by by_contra e; exact n ⟨u,a,x u,h,l u,e⟩,fun e => e.symm ▸ l u⟩

theorem exact_full (x y : Tree A) : Full (exactTrack x) y ↔ x = y :=
  ⟨fun h => funext h,fun e u => congrFun e u⟩

theorem exact_clean (x : Tree A) : ¬ Collision (exactTrack x) :=
  fun ⟨_,_,_,p,q,h⟩ => h (Eq.trans (Eq.symm p) q)

theorem blank_clean (A : Type) : ¬ Collision (blank A) := fun ⟨_,_,_,p,_⟩ => p

structure Side (A D : Type) where
  baseBits : Bits A
  certBits : Bool → Bits D

structure Certificates (A D : Type) (V : Bool → Tree A → Prop) where
  letter : Bool → D → A
  correct : Bool → Tree D → Prop
  sound : ∀ i c, correct i c → V i (letter i ∘ c)
  complete : ∀ i t, V i t → ∃ c, correct i c ∧ letter i ∘ c = t

variable {U : Tree A → Prop} {V : Bool → Tree A → Prop}

def Clash (s : Side A D) := Collision s.baseBits ∨ ∃ i, Collision (s.certBits i)
def BaseOK (U : Tree A → Prop) (s : Side A D) := ∃ x, Full s.baseBits x ∧ U x
def CertOK (C : Certificates A D V) (s : Side A D) :=
  ∀ i, ∃ c, Full (s.certBits i) c ∧ C.correct i c
def Mismatch (C : Certificates A D V) (s : Side A D) (i : Bool) :=
  ∃ u a b, s.baseBits u a ∧ s.certBits i u b ∧ a ≠ C.letter i b

theorem disagreement {C : Certificates A D V} {s : Side A D} {i : Bool}
    {x : Tree A} {c : Tree D} (n : ¬ Clash s)
    (base : Full s.baseBits x) (cert : Full (s.certBits i) c) :
    Mismatch C s i ↔ x ≠ C.letter i ∘ c := by
  constructor
  · rintro ⟨u,a,b,l,h,e⟩ eq
    have t := (unique_track (fun p => n (Or.inl p)) base u a).mp l
    have d := (unique_track (fun p => n (Or.inr ⟨i,p⟩)) cert u b).mp h
    exact e (by rw [t,d]; exact congrFun eq u)
  · intro ne
    by_contra h
    apply ne
    funext u
    by_contra bad
    exact h ⟨u,_,_,base u,cert u,bad⟩

theorem agreement {C : Certificates A D V} {s : Side A D} {i : Bool} {x : Tree A}
    (n : ¬ Clash s) (base : Full s.baseBits x) (cert : CertOK C s)
    (eq : ¬ Mismatch C s i) : V i x := by
  obtain ⟨c,l,h⟩ := cert i
  have t := not_not.mp (mt (disagreement (C := C) n base l).mpr eq)
  rw [t]
  exact C.sound _ _ h

inductive Value where
  | bottom
  | letter (m : Mark)
  | top
  deriving DecidableEq

noncomputable def decode (U : Tree A → Prop) (C : Certificates A D V) (s : Side A D) : Value :=
  if Clash s then .top else
    if BaseOK U s then
      if CertOK C s then
        if Mismatch C s true then
          if Mismatch C s false then .top else .letter (.force false)
        else .letter (.force true)
      else .letter .free
    else if CertOK C s then .letter .stop else .bottom

theorem exceptions (U : Tree A → Prop) (C : Certificates A D V) (s : Side A D) :
    (decode U C s ≠ .bottom ↔ Clash s ∨ BaseOK U s ∨ CertOK C s) ∧
    (decode U C s = .top ↔ Clash s ∨
      (BaseOK U s ∧ CertOK C s ∧ Mismatch C s false ∧ Mismatch C s true)) := by
  unfold decode
  split_ifs <;> simp_all

def sideFlags (U : Tree A → Prop) (C : Certificates A D V) (Y : Bool → Tree A → Prop)
    (s : Side A D) : Flags where
  C := CertOK C s
  H i := BaseOK U s ∧ CertOK C s ∧ Mismatch C s (!i)
  R i := BaseOK U s ∧ BaseOK (Y i) s

theorem base_iff {s : Side A D} {x : Tree A} (n : ¬ Clash s) (a : Full s.baseBits x)
    (K : Tree A → Prop) : BaseOK K s ↔ K x := by
  constructor
  · rintro ⟨y,l,e⟩
    have t : y = x := funext (fun u => (unique_track (fun p => n (Or.inl p)) a u _).mp (l u))
    rwa [← t]
  · exact fun e => ⟨x,a,e⟩

theorem decode_table {Y : Bool → Tree A → Prop} (cover : Covers U V Y)
    (dis : ∀ x, V false x → ¬ V true x) (C : Certificates A D V)
    (s : Side A D) (m : Mark) (e : decode U C s = .letter m) :
    Table m (sideFlags U C Y s) := by
  by_cases n : Clash s
  · simp [decode,n] at e
  by_cases d : BaseOK U s
  · obtain ⟨x,a,u⟩ := d
    have h : BaseOK U s := ⟨x,a,u⟩
    have b := fun i => base_iff n a (Y i)
    by_cases l : CertOK C s
    · have certain : ∀ i, ¬ Mismatch C s i → Y i x ∧ ¬ Y (!i) x :=
        fun i r => cover.2 i x (agreement n a l r)
      by_cases p : Mismatch C s true
      · by_cases q : Mismatch C s false
        · simp [decode,n,h,l,p,q] at e
        · have t := certain false q
          simp [decode,n,h,l,p,q] at e
          subst m
          simp [Table,sideFlags,h,l,p,q,b,t.1]; exact t.2
      · have q : Mismatch C s false := by
          by_contra bad
          exact dis x (agreement n a l bad) (agreement n a l p)
        have t := certain true p
        simp [decode,n,h,l,p] at e
        subst m
        simp [Table,sideFlags,h,l,p,q,b,t.1]; exact t.2
    · simp [decode,n,h,l] at e
      subst m
      obtain ⟨i,y⟩ := (cover.1 _).mp u
      exact ⟨iff_of_false l (by simp),fun _ => iff_of_false (fun t => l t.2.1) (by simp),
        i,h,(b i).mpr y⟩
  · by_cases l : CertOK C s
    · simp [decode,n,d,l] at e
      subst m
      simp [Table,sideFlags,d,l]
    · simp [decode,n,d,l] at e

def bare (D : Type) (x : Tree A) : Side A D := ⟨exactTrack x,fun _ => blank _⟩
def bothTracks (c : Bool → Tree D) (x : Bits A) : Side A D :=
  ⟨x,fun i => exactTrack (c i)⟩

theorem bare_free (C : Certificates A D V) {x : Tree A} (h : U x) :
    decode U C (bare D x) = .letter free := by
  have p : BaseOK U (bare D x) := ⟨x,(exact_full x x).mpr rfl,h⟩
  have no : ¬ CertOK C (bare D x) := by
    intro l
    obtain ⟨c,r,_⟩ := l true
    exact r []
  have n : ¬ Clash (bare D x) := by
    rintro (e|⟨_,e⟩)
    · exact exact_clean x e
    · exact blank_clean _ e
  simp [decode,n,p,no]

def Extends (s t : Side A D) :=
  (∀ u a, s.baseBits u a → t.baseBits u a) ∧
    ∀ i u a, s.certBits i u a → t.certBits i u a

theorem common_certificates (C : Certificates A D V) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) (t : Bool → Tree A) (v : ∀ i, V i (t i)) :
    ∃ c : Bool → Tree D,
      decode U C (bothTracks c (blank A)) = .letter stop ∧
      ∀ i, decode U C (bothTracks c (exactTrack (t i))) = .letter (force i) := by
  choose c ok eq using fun i => C.complete i _ (v i)
  have cert : ∀ x, CertOK C (bothTracks c x) :=
    fun _ i => ⟨_,(exact_full _ _).mpr rfl,ok i⟩
  have clean : ∀ x : Bits A, ¬ Collision x → ¬ Clash (bothTracks c x) := by
    rintro x n (e|⟨i,e⟩)
    · exact n e
    · exact exact_clean _ e
  have none : ¬ BaseOK U (bothTracks c (blank A)) := fun ⟨_,l,_⟩ => l []
  refine ⟨c,by simp [decode,cert,none,clean _ (blank_clean A)],?_⟩
  intro i
  have u : BaseOK U (bothTracks c (exactTrack (t i))) :=
    ⟨_,(exact_full _ _).mpr rfl,sub _ _ (v i)⟩
  have n := clean _ (exact_clean (t i))
  have diff : ∀ j, Mismatch C (bothTracks c (exactTrack (t i))) j ↔ t i ≠ t j := by
    intro j
    rw [disagreement n ((exact_full (t i) _).mpr rfl) ((exact_full (c j) _).mpr rfl),eq]
  have ne : t false ≠ t true := fun h => dis _ (v false) (h.symm ▸ v true)
  cases i <;> simp [decode,n,cert,u,diff,ne]

-- Simultaneous four-way comparison for synchronized bit tracks.
theorem four_tracks {I : Type} [Fintype I] (C : Certificates A D V)
    (sub : ∀ i x, V i x → U x) (dis : ∀ x, V false x → ¬ V true x)
    (test : Recognizes J U) (no : ¬ Feasible J U V)
    (obs : I → Side A D → Prop)
    (mono : ∀ i s t, Extends s t → obs i s → obs i t)
    (localTest : ∀ i, Recognizes J (fun x => obs i (bare D x))) :
    ∃ s : Mark → Side A D, (∀ m, decode U C (s m) = .letter m) ∧
      ∀ m, Lower m → ∀ i j, obs j (s m) → obs j (s (force i)) := by
  obtain ⟨u,h,together⟩ := triple sub test no _ localTest
  choose t v l using together
  obtain ⟨c,p,q⟩ := common_certificates C sub dis t v
  let s : Mark → Side A D
    | .free => bare D u
    | .stop => bothTracks c (blank A)
    | .force i => bothTracks c (exactTrack (t i))
  refine ⟨s,?_,?_⟩
  · rintro (_|_|i)
    · exact bare_free C h
    · exact p
    · exact q i
  · rintro _ (rfl|rfl) i j e
    · exact mono j (bare D (t i)) _ ⟨fun _ _ => id,fun _ _ _ => False.elim⟩ (l i j e)
    · exact mono j (s stop) _ ⟨fun _ _ => False.elim,fun _ _ _ => id⟩ e

end Index
