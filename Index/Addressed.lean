module
public import Index.IndexCompleteness
@[expose] public section
namespace Index
namespace Addressed
open scoped Classical
variable {J : Band} {A D Q : Type} [Fintype A] [Fintype D] (loc : Bit A D → Addr)

def readBit (J : Band) (i : Bit A D) (t : View J) := (t (loc i)).2 = true

def here (t : View J) : Side A D :=
  let p := fun v => (sample (readBit loc J) t v).2
  ⟨fun v a => p v (.inl a),fun i v d => p v (.inr (i,d))⟩

variable {V : Bool → Tree A → Prop}

noncomputable def showBits (U : Tree A → Prop) (C : Certificates A D V) (x : View J) :=
  exposedGame (skeleton (Prod.fst ∘ x))
    (fun u => decode U C (here loc (subtree x (true::slot u))))

theorem lift_inner [Fintype Q] (B : Machine J Q) (l h : Board J) (pair : VectorLE B l h) (q : Q) :
    OrderedLanguage bitStep J (fun t => Accept B q (pack l h (here (J := J) loc t))) := by
  let T := pull (collapse B (layout A D l h)) (Prod.snd : Signals (Letter J × Bool) (Bit A D) → _)
  have m : MonotoneInput T := by
    intro r a p z P le
    apply collapse_mono B (layout A D l h) p z rfl rfl
    apply hub_mono
    intro i w
    by_cases y : p i
    · simp only [ite_eq_left y,ite_eq_left (le i y)]; exact id
    · simp only [ite_eq_right y]
      split
      · exact pair w
      · exact id
  have ok : ∀ i : Bit A D, OrderedLanguage bitStep J (readBit loc J i) :=
    fun i => ordered_address bitStep J (fun z => z.2 = true) (fun _ _ e _ => e.2.2) _
  apply ordered_iff (ordered_queries T q m (fun _ _ _ _ _ _ => id) ok)
  intro t
  have eq : tracks (here (J := J) loc t) = Prod.snd ∘ sample (readBit loc J) t := by
    funext v i
    cases i <;> rfl
  unfold pack
  rw [← collapse_exact,eq]
  rfl


theorem positive_lift {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    (C : Certificates A D V) (test : Recognizes J (total (J := J) (decoder U C))) :
    PositiveBitLanguage J (showBits loc (J := J) U C) := by
  obtain ⟨Q,f,B,q,e⟩ := test
  obtain ⟨l,h,lose,win,pair⟩ := simultaneous (fun _ : Unit => B)
  let s := fun t => pack l h (here (J := J) loc t)
  have ok : ∀ i, OrderedLanguage bitStep J (fun y => Accept B i (s y)) :=
    lift_inner loc B l h (pair ())
  have m : MonotoneInput (readSide B) :=
    fun _ _ _ _ _ le ⟨v,a,k⟩ => ⟨v,fun i b => le _ (a i b),k⟩
  have outer := ordered_queries (readSide B) q m
    (fun _ a b r _ _ ⟨v,p,w⟩ => ⟨v,p,by rw [← r.1]; exact w⟩) ok
  apply bit_order.mp
  apply ordered_iff outer
  intro t
  let x := fun u => ((t (slot u)).1,s (subtree t (true::slot u)))
  let y := encode (outerLayout J) x
  have heads : skeleton y = skeleton (Prod.fst ∘ t) := funext (fun u => encode_head _ _ u)
  have sides : (fun u => decoder U C (subtree y (true::slot u))) =
      (fun u => decode U C (here loc (subtree t (true::slot u)))) := by
    funext u
    unfold y decoder
    rw [encode_side]
    change decode U C (unpack A D (pack l h (here (J := J) loc _))) = _
    rw [unpack_pack lose win]
  refine (read_side_exact B q t s).trans ((e y).trans ?_)
  change exposedGame (skeleton y) (fun u => decoder U C (subtree y (true::slot u))) ↔ _
  rw [heads,sides]
  rfl


variable {U : Tree A → Prop} {C : Certificates A D V}

theorem visible_check {P : Side A D → Prop}
    (h : Recognizes J (fun t => P (unpack A D (J := J) t))) :
    OrderedLanguage bitStep J (fun t : View J => P (here loc t)) := by
  obtain ⟨S,f,B,q,e⟩ := h
  obtain ⟨l,r,no,yes,pair⟩ := simultaneous (fun _ : Unit => B)
  apply ordered_iff (lift_inner loc B l r (pair ()) q)
  intro t
  simp only [e,unpack_pack no yes]

theorem reveal {P : Side A D → Prop} (h : Protected J P) :
    Recognizes J (fun t : View J => Clash (here loc t) ∨ P (here loc t)) := by
  obtain ⟨S,f,B,q,_,e⟩ := visible_check loc (P := fun s => Clash s ∨ P s) h
  exact ⟨S,f,B,q,e⟩

def missing (s : Side A D) (i : Bool) := ∃ u, ∀ d, ¬ s.certBits i u d

omit [Fintype A] in
theorem missing_test (J : Band) (i : Bool) :
    Recognizes J (fun t : View J => missing (here loc t) i) := by
  let K := fun d : D => fun t : View J =>
    (t (loc (.inr (i,d)))).2 = false
  have ok : ∀ d, Recognizes J (K d) := by
    intro d
    obtain ⟨S,f,B,q,_,e⟩ := ordered_address (A := Letter J × Bool) (· = ·) J
      (fun z => z.2 = false) (by rintro _ _ rfl; exact id)
      (loc (.inr (i,d)))
    exact ⟨S,f,B,q,e⟩
  apply iff_language (some_queries ok (fun z => ∀ d, z.2 d) (fun _ _ _ m p d => m _ (p d)))
  intro t
  simp [missing,here,sample,K,readBit]

theorem absent_certificate (ok : ∀ i, Recognizes J (fun t => ¬ C.correct i t)) :
    Recognizes J (fun t : View J => Clash (here loc t) ∨ ¬ CertOK C (here loc t)) := by
  have one : ∀ i, Recognizes J (fun t : View J =>
      let s := here loc t
      Clash s ∨ ¬ ∃ c, Full (s.certBits i) c ∧ C.correct i c) := by
    intro i
    have bad := track_test (fun d => Sum.inr (i,d) : D → Bit A D) (fun s => s.certBits i)
      (J := J) (fun _ _ _ => Iff.rfl) (fun _ n e => n (Or.inr ⟨i,e⟩)) (ok i)
    apply iff_language (union_test (missing_test loc J i) (reveal loc bad))
    intro t
    let s := here loc t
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


theorem ordinary_tests (test : Recognizes J U) (ok : ∀ i, Recognizes J (C.correct i))
    (bad : ∀ i, Recognizes J (fun t => ¬ C.correct i t)) (r : Request) :
    Recognizes J (fun t : View J => let s := here loc t
      Clash s ∨ ask (ordinaryFlags U C s) r) := by
  cases r with
  | cert => exact reveal loc (cert_test ok)
  | hard i => exact reveal loc (protected_and (base_test test)
      (protected_and (cert_test ok) (mismatch_test J C (!i))))
  | predict i =>
    exact iff_language (inter (reveal loc (base_test (D := D) test))
      (union_test (absent_certificate loc bad) (reveal loc (mismatch_test J C (!i))))) (fun t => by
        simp only [ask,ordinaryFlags]; tauto)


theorem exposed_ordinary (width : 3 ≤ J.width) (test : Recognizes J U)
    (ok : ∀ i, Recognizes J (C.correct i)) (bad : ∀ i, Recognizes J (fun t => ¬ C.correct i t))
    (dis : ∀ x, V false x → ¬ V true x) :
    Recognizes J (showBits loc (J := J) U C) := by
  let read := fun t : View J => decode U C (here loc t)
  let L := fun i (t : View J) => let s := here loc t
    Clash s ∨ ask (ordinaryFlags U C s) i
  have tests : ∀ i, Recognizes J (L i) := ordinary_tests loc test ok bad
  have valid : ∀ t m, read t = .letter m → Table m (flags (fun i => L i t)) := by
    intro t m e
    have n : ¬ Clash (here loc t) := by intro l; simp [read,decode,l] at e
    simp only [L,n,false_or]
    exact ordinary_table dis _ _ e
  obtain ⟨bot,top⟩ := exception_tests test ok
  have n := all_queries (K := fun _ : Unit => fun t : View J => read t ≠ .bottom)
    (fun _ => ordered_forget (visible_check loc (P := fun s => decode U C s ≠ .bottom) bot))
    (fun x => x.1.1.1 = false → x.2 ()) (fun _ _ _ m p l => m _ (p l))
  have t := some_queries (K := fun _ : Unit => fun t : View J => read t = .top)
    (fun _ => ordered_forget (visible_check loc (P := fun s => decode U C s = .top) top))
    (fun x => x.1.1.1 = false ∧ x.2 ()) (fun _ _ _ m p => ⟨p.1,m _ p.2⟩)
  obtain ⟨Q,f,B,q,query,h⟩ := forecasts J width
  let T := pull B (fun s : Signals (Letter J × Bool) Request => (s.1.1,flags s.2))
  have mono : MonotoneInput T := fun r x p z P m =>
    query r x.1 (flags p) (flags z) _ ⟨m _,fun _ => m _,fun _ => m _⟩
  apply iff_language (inter n (union_test t (compile_queries mono q tests)))
  intro x
  let v := fun u => read (subtree x (true::slot u))
  let g := skeleton (Prod.fst ∘ x)
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  change (N ∧ (P ∨ Accept T q (sample L x))) ↔ (N ∧ (P ∨ F g (fun u => ordinary (v u))))
  refine and_congr_right (fun y => ?_)
  by_cases z : P
  · exact iff_of_true (.inl z) (.inl z)
  simp only [z,false_or]
  apply h g (fun u => ordinary (v u)) (fun u => flags (sample L x u).2)
  intro u a
  have e : v u = .letter (ordinary (v u)) := by
    cases k : v u with
    | bottom => exact False.elim (y u a k)
    | top => exact False.elim (z ⟨u,a,k⟩)
    | letter => rfl
  exact valid _ _ e


theorem exposed_upper (width : 3 ≤ J.width) (test : Recognizes J U)
    (ok : ∀ i, Recognizes J (C.correct i)) (dis : ∀ x, V false x → ¬ V true x) :
    PositiveBitLanguage (larger J) (showBits loc (J := J) U C) := by
  let read := fun t : View J => decode U C (here loc t)
  let L := fun i (t : View J) => answersWide U C (here loc t) i
  have tests : ∀ i, OrderedLanguage bitStep J (L i) := by
    rintro (_|i|i)
    · exact visible_check loc (P := fun s => Clash s ∨ CertOK C s) (cert_test ok)
    · exact visible_check loc (P := fun s => Clash s ∨ (BaseOK U s ∧ CertOK C s ∧ Mismatch C s (!i)))
        (protected_and (base_test test) (protected_and (cert_test ok) (mismatch_test J C (!i))))
    · exact visible_check loc (P := fun s => Clash s ∨ BaseOK U s) (base_test test)
  obtain ⟨bot,top⟩ := exception_tests test ok
  let bn := fun _ : Unit => fun t : View J => read t ≠ .bottom
  let bt := fun _ : Unit => fun t : View J => read t = .top
  let nn := fun x : Signals (Letter J × Bool) Unit => x.1.1.1 = false → x.2 ()
  let tt := fun x : Signals (Letter J × Bool) Unit => x.1.1.1 = false ∧ x.2 ()
  have n := ordered_iff (ordered_queries (K := bn) (everywhere J nn) ()
    (fun _ _ _ _ _ m p => ⟨fun y => m _ (p.1 y),p.2⟩)
    (fun _ _ _ r _ _ p => ⟨fun y => p.1 (by rw [r.1]; exact y),p.2⟩)
    (fun _ => visible_check loc (P := fun s => decode U C s ≠ .bottom) bot))
    (fun x => all_exact J nn (sample bn x))
  have t := ordered_iff (ordered_queries (K := bt) (somewhere J tt) ()
    (fun _ _ _ _ _ m => Or.imp (fun p => ⟨p.1,m _ p.2⟩) id)
    (fun _ _ _ r _ _ => Or.imp (fun p => ⟨by rw [← r.1]; exact p.1,p.2⟩) id)
    (fun _ => visible_check loc (P := fun s => decode U C s = .top) top))
    (fun x => some_exact J tt (sample bt x))
  obtain ⟨a,adj⟩ := adjacent_pair width true
  have path := ordered_queries (pathOnly a) none (path_mono a)
    (fun _ _ _ r _ _ => by simp only [pathOnly,pull,r.1]; exact id) tests
  have game := ordered_queries (directPlay J) ()
    (fun _ _ _ _ _ m => allow_mono m (fun _ => id))
    (fun _ _ _ r _ _ => by simp only [directPlay,r.1]; exact id)
    (fun i => ordered_widen (tests i))
  apply bit_order.mp
  apply ordered_iff (ordered_and (ordered_widen n)
    (ordered_or (ordered_widen t) (ordered_and (ordered_widen path) game)))
  intro x
  let s := fun u => here loc (subtree x (true::slot u))
  let v := decode U C ∘ s
  let f := ordinary ∘ v
  let g := skeleton (Prod.fst ∘ x)
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  change (N ∧ (P ∨ Accept (pathOnly a) none (sample L x) ∧
    Accept (directPlay J) () (sample L x))) ↔ (N ∧ (P ∨ F g f))
  refine and_congr_right (fun y => ?_)
  by_cases z : P
  · exact iff_of_true (.inl z) (.inl z)
  simp only [z,false_or]
  have ans : ∀ u, (g u).1 = false → decode U C (s u) = .letter (f u) := by
    intro u e
    change v u = .letter (ordinary (v u))
    cases k : v u with
    | bottom => exact False.elim (y u e k)
    | top => exact False.elim (z ⟨u,e,k⟩)
    | letter => rfl
  have good : Valid g f (fun u => adjusted (sample L x u).2) :=
    fun u h => (wide_table dis (ans u h)).1
  refine and_congr (path_test adj good) ?_
  apply embed (mod_bound g f) (fun u => (u,())) (fun _ _ h => congrArg Prod.fst h) _ []
  intro u Y
  have e : color (larger J) (bump J (g u).2) = priority g u := by
    simp only [color,priority,larger,bump,up]; omega
  change legal (g u).1 (f u) (fun i => Y (priority g u) (i::u,())) ↔
    allow (g u).1 (answersWide U C (s u)) (fun i => Y (color (larger J) (bump J (g u).2)) (i::u,()))
  rw [e]
  cases d : (g u).1
  · exact ((wide_table dis (ans u d)).2 _).symm
  · rfl

end Addressed
end Index
