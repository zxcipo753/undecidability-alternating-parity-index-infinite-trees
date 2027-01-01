module
public import Index.VisibleOrdinary
@[expose] public section
namespace Index
open Mark
variable {J : Band} {A D : Type}

theorem ordered_widen {R : A → A → Prop} {P : Tree A → Prop} (h : OrderedLanguage R J P) :
    OrderedLanguage R (larger J) P := by
  obtain ⟨Q,f,B,q,m,e⟩ := h
  refine ⟨_,f,widen B (keep J),q,fun r a b u _ => m r a b u _,fun t => ?_⟩
  unfold Accept
  rw [widen_run B (keep J) (fun _ => rfl)]
  exact e t

abbrev SignalView (J : Band) := Signals (Letter J × Bool) Request

def adjusted (p : Request → Prop) : Flags :=
  ⟨p .cert,fun i => p (.hard i),fun i => p (.predict i) ∧ (¬ p .cert ∨ p (.hard i))⟩

def pathOnly (a : Pair J true) : Test J (SignalView J) (Phase J) :=
  pull (guardTest a) (fun z => (z.1.1,adjusted z.2))

theorem path_mono (a : Pair J true) : MonotoneInput (pathOnly a) := by
  intro q s x y P h z i c t e
  apply z i c t
  cases e with
  | wait => exact .wait
  | start k o => exact .start k o
  | skip k p le => exact .skip k p le
  | take k p le hit =>
    apply Challenge.take (s := (s.1,adjusted x)) k p le
    cases p
    · exact ⟨hit.1,fun u => hit.2 (h _ u)⟩
    · exact hit

def allow (a : Bool) (p : Request → Prop) (Y : Bool → Prop) :=
  if a then ∃ i, Y i else
    (p (.predict false) ∧ ∀ i, Y i) ∨ ∃ i, p (.hard i) ∧ Y i

theorem allow_mono {a : Bool} {p q : Request → Prop} {X Y : Bool → Prop}
    (h : ∀ r, p r → q r) (m : ∀ i, X i → Y i) : allow a p X → allow a q Y := by
  cases a
  · exact Or.imp (fun u => ⟨h _ u.1,fun i => m i (u.2 i)⟩)
      (fun ⟨i,s,t⟩ => ⟨i,h _ s,m _ t⟩)
  · exact fun ⟨i,s⟩ => ⟨i,m _ s⟩

def directPlay (J : Band) : Test (larger J) (SignalView J) Unit where
  delta _ z P := allow z.1.1.1 z.2 (fun i => P (i,(),bump J z.1.1.2))
  mono _ _ _ _ h := allow_mono (fun _ => id) (fun _ => h _)

def answersWide (U : Tree A → Prop) {V : Bool → Tree A → Prop} (C : Certificates A D V)
    (s : Side A D) : Request → Prop
  | .cert => Clash s ∨ CertOK C s
  | .hard i => Clash s ∨ (BaseOK U s ∧ CertOK C s ∧ Mismatch C s (!i))
  | .predict _ => Clash s ∨ BaseOK U s

variable {V : Bool → Tree A → Prop} {C : Certificates A D V} {U : Tree A → Prop}

theorem wide_table (dis : ∀ x, V false x → ¬ V true x)
    {s : Side A D} {m : Mark} (e : decode U C s = .letter m) :
    Table m (adjusted (answersWide U C s)) ∧
    ∀ Y, allow false (answersWide U C s) Y ↔ Adam m Y := by
  have n : ¬ Clash s := by intro z; simp [decode,z] at e
  have b : BaseOK U s ↔ m ≠ stop := by
    unfold decode at e
    split_ifs at e <;> simp_all <;> subst m <;> simp
  have eq : adjusted (answersWide U C s) = ordinaryFlags U C s := by
    simp only [adjusted,answersWide,n,false_or,ordinaryFlags]
    congr 1
    funext i
    apply propext
    tauto
  have a := ordinary_table dis s m e
  refine ⟨eq.symm ▸ a,?_⟩
  intro Y
  have h : ∀ i, answersWide U C s (.hard i) ↔ m = force i := by
    intro i
    simp only [answersWide,n,false_or]
    exact a.2.1 i
  have d : answersWide U C s (.predict false) ↔ m ≠ stop := by
    simp only [answersWide,n,false_or,b]
  simp only [allow,Bool.false_eq_true,ite_false,d,h]
  cases m with
  | free => simp [Adam]
  | stop => simp [Adam]
  | force i =>
    constructor
    · rintro (⟨_,x⟩|⟨j,e,y⟩)
      · exact x i
      · exact (Mark.force.inj e).symm ▸ y
    · exact fun y => Or.inr ⟨i,rfl,y⟩

variable [Fintype A] [Fintype D]

theorem exposed_upper (width : 3 ≤ J.width) (test : Recognizes J U)
    (ok : ∀ i, Recognizes J (C.correct i)) (dis : ∀ x, V false x → ¬ V true x) :
    PositiveBitLanguage (larger J) (exposed (J := J) U C) := by
  let read := fun t : View J => decode U C (innerSide A D t)
  let L := fun i (t : View J) => answersWide U C (innerSide A D t) i
  have tests : ∀ i, OrderedLanguage bitStep J (L i) := by
    rintro (_|i|i)
    · exact visible_check (P := fun s => Clash s ∨ CertOK C s) (cert_test ok)
    · exact visible_check (P := fun s => Clash s ∨ (BaseOK U s ∧ CertOK C s ∧ Mismatch C s (!i)))
        (protected_and (base_test test) (protected_and (cert_test ok) (mismatch_test J C (!i))))
    · exact visible_check (P := fun s => Clash s ∨ BaseOK U s) (base_test test)
  obtain ⟨bot,top⟩ := exception_tests test ok
  let bn := fun _ : Unit => fun t : View J => read t ≠ .bottom
  let bt := fun _ : Unit => fun t : View J => read t = .top
  let nn := fun x : Signals (Letter J × Bool) Unit => x.1.1.1 = false → x.2 ()
  let tt := fun x : Signals (Letter J × Bool) Unit => x.1.1.1 = false ∧ x.2 ()
  have n := ordered_iff (ordered_queries (K := bn) (everywhere J nn) ()
    (fun _ _ _ _ _ m p => ⟨fun y => m _ (p.1 y),p.2⟩)
    (fun _ _ _ r _ _ p => ⟨fun y => p.1 (by rw [r.1]; exact y),p.2⟩)
    (fun _ => visible_check (P := fun s => decode U C s ≠ .bottom) bot))
    (fun x => all_exact J nn (sample bn x))
  have t := ordered_iff (ordered_queries (K := bt) (somewhere J tt) ()
    (fun _ _ _ _ _ m => Or.imp (fun p => ⟨p.1,m _ p.2⟩) id)
    (fun _ _ _ r _ _ => Or.imp (fun p => ⟨by rw [← r.1]; exact p.1,p.2⟩) id)
    (fun _ => visible_check (P := fun s => decode U C s = .top) top))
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
  let s := fun u => innerSide A D (subtree x (true::slot u))
  let v := decode U C ∘ s
  let f := ordinary ∘ v
  let g := skeleton (Prod.fst ∘ x)
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  unfold exposed
  rw [← show s = querySide A D (Prod.snd ∘ x) from funext (side_address x)]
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

end Index
