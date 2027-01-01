module
public import Index.PositiveLift
@[expose] public section
namespace Index
open scoped Classical
open Mark
variable {J : Band} {A D Q : Type} {V : Bool → Tree A → Prop} {U : Tree A → Prop}

def coPair : Band := ⟨0,2,le_rfl⟩

theorem fit_pair {K : Band} (two : K.width = 2) (width : 3 ≤ J.width)
    {L : Tree A → Prop} (t : Recognizes K L) : Recognizes J L :=
  fewer (count_bound t) (by omega)

theorem both_certificates [Fintype A] (width : 3 ≤ J.width) (reg : ∀ i, Regular (V i)) :
    ∃ (D : Type) (_ : Fintype D) (C : Certificates A D V),
      (∀ i, Recognizes J (C.correct i)) ∧ ∀ i, Recognizes J (fun t => ¬ C.correct i t) := by
  unfold Regular Recognizes at reg
  choose K S fin B q ok using reg
  let C := certify K B q ok
  have small : ∀ i, Recognizes coPair (C.correct i) := by
    intro i
    let a : Pair coPair true := ⟨⟨0,by decide⟩,⟨1,by decide⟩,by decide,rfl⟩
    let row := fun t : Tape A K S => t.2 i
    let T := traceTest (B i) Prod.fst row a
    have h : Recognizes coPair (Accept T none) :=
      ⟨_,inferInstance,T,none,fun _ => Iff.rfl⟩
    exact iff_language (inter (root_letter coPair (fun d => (row d (q i)).1)) h)
      (fun _ => ⟨fun e => check_trace (a := a) (B := B i) (row := row) (letter := Prod.fst)
        rfl e.1 e.2,fun e => ⟨e.1,build_trace e⟩⟩)
  exact ⟨_,inferInstance,C,fun i => fit_pair rfl width (small i),
    fun i => fit_pair rfl width (complement (small i))⟩

variable [Fintype A] [Fintype D] {C : Certificates A D V}

abbrev View (J : Band) := Tree (Letter J × Bool)

theorem visible_check {P : Side A D → Prop}
    (h : Recognizes J (fun t => P (unpack A D (J := J) t))) :
    OrderedLanguage bitStep J (fun t : View J => P (innerSide A D t)) := by
  obtain ⟨S,f,B,q,e⟩ := h
  obtain ⟨l,r,no,yes,pair⟩ := simultaneous (fun _ : Unit => B)
  apply ordered_iff (lift_inner (A := A) (D := D) B l r (pair ()) q)
  intro t
  simp only [e,unpack_pack no yes]

theorem reveal {P : Side A D → Prop} (h : Protected J P) :
    Recognizes J (fun t : View J => Clash (innerSide A D t) ∨ P (innerSide A D t)) := by
  obtain ⟨S,f,B,q,_,e⟩ := visible_check (P := fun s => Clash s ∨ P s) h
  exact ⟨S,f,B,q,e⟩

def missing (s : Side A D) (i : Bool) := ∃ u, ∀ d, ¬ s.certBits i u d

theorem missing_test (J : Band) (i : Bool) :
    Recognizes J (fun t : View J => missing (innerSide A D t) i) := by
  let K := fun d : D => fun t : View J =>
    (t (probePath (.inr (i,d) : Bit A D) Finset.univ.toList)).2 = false
  have ok : ∀ d, Recognizes J (K d) := by
    intro d
    obtain ⟨S,f,B,q,_,e⟩ := ordered_address (A := Letter J × Bool) (· = ·) J
      (fun z => z.2 = false) (by rintro _ _ rfl; exact id)
      (probePath (.inr (i,d) : Bit A D) Finset.univ.toList)
    exact ⟨S,f,B,q,e⟩
  apply iff_language (some_queries ok (fun z => ∀ d, z.2 d) (fun _ _ _ m p d => m _ (p d)))
  intro t
  simp [missing,innerSide,sample,K,directSlot]

theorem absent_certificate (ok : ∀ i, Recognizes J (fun t => ¬ C.correct i t)) :
    Recognizes J (fun t : View J => Clash (innerSide A D t) ∨ ¬ CertOK C (innerSide A D t)) := by
  have one : ∀ i, Recognizes J (fun t : View J =>
      let s := innerSide A D t
      Clash s ∨ ¬ ∃ c, Full (s.certBits i) c ∧ C.correct i c) := by
    intro i
    have bad := track_test (fun d => Sum.inr (i,d) : D → Bit A D) (fun s => s.certBits i)
      (J := J) (fun _ _ _ => Iff.rfl) (fun _ n e => n (Or.inr ⟨i,e⟩)) (ok i)
    apply iff_language (union_test (missing_test (A := A) (D := D) J i) (reveal bad))
    intro t
    let s := innerSide A D t
    change (missing s i ∨ Clash s ∨ ∃ c, Full (s.certBits i) c ∧ ¬ C.correct i c) ↔
      (Clash s ∨ ¬ ∃ c, Full (s.certBits i) c ∧ C.correct i c)
    by_cases n : Clash s
    · exact iff_of_true (.inr (.inl n)) (.inl n)
    simp only [n,false_or]
    constructor
    · rintro (⟨u,h⟩|⟨c,h,z⟩) ⟨d,g,y⟩
      · exact h _ (g u)
      · have e : d = c := funext (fun u =>
          (unique_track (fun k => n (.inr ⟨i,k⟩)) h u _).mp (g u))
        exact z (e ▸ y)
    · intro h
      apply or_iff_not_imp_left.mpr
      intro none
      unfold missing at none
      push Not at none
      choose c v using none
      exact ⟨c,v,fun k => h ⟨c,v,k⟩⟩
  exact iff_language (union_test (one false) (one true)) (fun t => by
    simp only [CertOK,Bool.forall_bool,not_and_or]; exact or_or_or_comm.trans (by simp))

def ordinaryFlags (U : Tree A → Prop) (C : Certificates A D V) (s : Side A D) : Flags where
  C := CertOK C s
  H i := BaseOK U s ∧ CertOK C s ∧ Mismatch C s (!i)
  R i := BaseOK U s ∧ (¬ CertOK C s ∨ Mismatch C s (!i))

omit [Fintype A] [Fintype D] in
theorem ordinary_table (dis : ∀ x, V false x → ¬ V true x)
    (s : Side A D) (m : Mark) (e : decode U C s = .letter m) :
    Table m (ordinaryFlags U C s) := by
  by_cases n : Clash s
  · simp [decode,n] at e
  by_cases d : BaseOK U s
  · by_cases c : CertOK C s
    · by_cases y : Mismatch C s true
      · by_cases z : Mismatch C s false
        · simp [decode,n,d,c,y,z] at e
        · simp [decode,n,d,c,y,z] at e
          subst m
          simp [Table,ordinaryFlags,d,c,y,z]
      · have z : Mismatch C s false := by
          obtain ⟨x,h,_⟩ := d
          exact Classical.byContradiction (fun k => dis x (agreement n h c k) (agreement n h c y))
        simp [decode,n,d,c,y] at e
        subst m
        simp [Table,ordinaryFlags,d,c,y,z]
    · simp [decode,n,d,c] at e
      subst m
      simp [Table,ordinaryFlags,d,c]
  · by_cases c : CertOK C s
    · simp [decode,n,d,c] at e
      subst m
      simp [Table,ordinaryFlags,d,c]
    · simp [decode,n,d,c] at e

end Index
