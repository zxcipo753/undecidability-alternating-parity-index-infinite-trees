module
public import Index.VisibleUpper
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {L N : Tree Bool → Prop}

-- Two independent selector bits. Setting both selects the union.
def selectRoots (L N : Tree Bool → Prop) (t : Tree Bool) :=
  (t [] = true ∧ L (subtree t [false])) ∨ (t [true] = true ∧ N (subtree t [false]))

def UpwardBits (L : Tree Bool → Prop) :=
  ∀ s t, (∀ u, s u = true → t u = true) → L s → L t

theorem positive_increases (h : PositiveLetter J L) : UpwardBits L := by
  obtain ⟨Q,f,B,q,m,e⟩ := h
  intro s t p w
  apply (e t).mp
  refine increasing ?_ ((e s).mpr w)
  rintro ⟨u,r⟩ P
  change B.delta r (s u) _ → B.delta r (t u) _
  cases a : s u
  · cases t u
    · exact id
    · exact m r _
  · rw [p u a]
    exact id

theorem ordered_left {R : Bool → Bool → Prop} (h : OrderedLanguage R J L) :
    OrderedLanguage R J (fun t => L (subtree t [false])) := by
  obtain ⟨Q,f,B,q,p,e⟩ := h
  refine ⟨_,inferInstance,nextTest B q false,none,?_,fun t => ?_⟩
  · rintro (_|r) a b h P
    · exact id
    · exact p r a b h _
  · unfold Accept
    rw [one_step (run_bound _ _)]
    change Win (run (nextTest B q false) t) true ([false],some q) ↔ _
    rw [subtree_exact]
    exact (embed (run_bound B _) (fun z => (z.1,some z.2))
      (by rintro ⟨v,r⟩ ⟨w,s⟩; simp) (fun _ _ => Iff.rfl) ([],q)).trans (e _)

theorem select_order {R : Bool → Bool → Prop} (inc : ∀ a b, R a b → a = true → b = true)
    (l : OrderedLanguage R J L) (n : OrderedLanguage R J N) :
    OrderedLanguage R J (selectRoots L N) :=
  ordered_or (ordered_and (ordered_address R J (· = true) inc []) (ordered_left l))
    (ordered_and (ordered_address R J (· = true) inc [true]) (ordered_left n))

theorem select_section {R : Bool → Bool → Prop} (h : OrderedLanguage R J (selectRoots L N))
    (i : Bool) : OrderedLanguage R J (if i then N else L) := by
  obtain ⟨Q,f,B,q,m,e⟩ := h
  let F := sectionFn B q (!i) (fun t => t [] = i)
  refine ⟨_,inferInstance,rootTest B F,none,?_,fun x => ?_⟩
  · rintro (_|r) a b l P
    · exact F.mono _ _ (fun s => m s a b l _)
    · exact m r a b l _
  · have eq : ∀ y : Tree Bool, y [] = i →
        (Accept B q (joinAt (!i) x y) ↔ (if i then N else L) x) := by
      intro y z
      rw [e,selectRoots,join_children,show joinAt (!i) x y [] = !i from rfl,
        show joinAt (!i) x y [true] = y [] from rfl,z]
      cases i <;> simp
    rw [root_exact]
    constructor
    · rintro ⟨y,z,w⟩
      exact (eq y z).mp ((join_exact B q _ _ _).mpr w)
    · exact fun w => ⟨fun _ => i,rfl,(join_exact B q _ _ _).mp ((eq _ rfl).mpr w)⟩

theorem ordinary_order {A : Type} {H : Tree A → Prop} :
    Recognizes J H ↔ OrderedLanguage (· = ·) J H := by
  refine ⟨?_,ordered_forget⟩
  rintro ⟨Q,f,B,q,e⟩
  exact ⟨_,f,B,q,by rintro _ _ _ rfl _; exact id,e⟩

theorem select_ordinary :
    Recognizes J (selectRoots L N) ↔ Recognizes J L ∧ Recognizes J N := by
  simp only [ordinary_order]
  exact ⟨fun h => ⟨select_section h false,select_section h true⟩,
    fun h => select_order (by rintro _ _ rfl; exact id) h.1 h.2⟩

theorem select_positive :
    PositiveLetter J (selectRoots L N) ↔ PositiveLetter J L ∧ PositiveLetter J N := by
  simp only [← letter_order]
  exact ⟨fun h => ⟨select_section h false,select_section h true⟩,
    fun h => select_order (fun _ _ e _ => e.2) h.1 h.2⟩

def positiveGame (J : Band) := codedBit (fun t : View J => W (J := J) (Prod.fst ∘ t))

theorem game_positive (J : Band) : PositiveLetter J (positiveGame J) := by
  obtain ⟨Q,f,B,q,e⟩ := game_test J
  exact coded_positive ⟨_,f,pull B Prod.fst,q,fun _ _ _ => id,fun t => e (Prod.fst ∘ t)⟩

theorem game_strict (J : Band) : ¬ Recognizes (up J) (positiveGame J) := by
  rintro ⟨Q,f,B,q,e⟩
  apply shift_exclusion J
  let H := fun t : View J => W (J := J) (Prod.fst ∘ t)
  let T := collapse B (bitLayout (Letter J))
  refine ⟨_,f,pull T (fun a => (a,false)),q,fun g => ?_⟩
  let t : View J := fun u => (g u,false)
  change Accept T q t ↔ H t
  exact (collapse_exact B (bitLayout (Letter J)) t q).trans ((e _).trans (bit_retract H t))

def PositiveCount (L : Tree Bool → Prop) (n : ℕ) :=
  ∃ (J : Band) (Q : Type) (_ : Fintype Q) (B : Test J Bool Q) (q : Q) (l : List (Color J)),
    (∀ r P, B.delta r false P → B.delta r true P) ∧
    l.Pairwise (· < ·) ∧ l.length ≤ n ∧ Supports B l ∧ ∀ t, Accept B q t ↔ L t

def PositiveMinimum (L : Tree Bool → Prop) (n : ℕ) :=
  PositiveCount L n ∧ ∀ m < n, ¬ PositiveCount L m

theorem positive_count (h : PositiveLetter J L) : PositiveCount L J.width := by
  obtain ⟨Q,f,B,q,p,e⟩ := h
  exact ⟨J,Q,f,B,q,List.finRange _,p,List.pairwise_lt_finRange _,by simp,
    fun _ _ _ _ l => B.mono _ _ _ _ (fun x => l x (by simp)),e⟩

theorem ordinary_count {n : ℕ} (h : PositiveCount L n) : AtMost L n := by
  obtain ⟨K,Q,f,B,q,l,_,t⟩ := h
  exact ⟨K,Q,f,B,q,l,t⟩

theorem positive_fit (h : PositiveCount L J.width) (no : ¬ Recognizes (up J) L) :
    PositiveLetter J L := by
  obtain ⟨K,Q,fin,B,q,l,p,ord,le,sub,e⟩ := h
  rcases start_parity K l J.lo with v|v
  · obtain ⟨f,m⟩ := fit_rename (K := J) l ord J.lo v le_rfl (by omega)
    exact ⟨_,fin,widen B f,q,fun r _ => p r _,fun t => (rename_index sub m t q).trans (e t)⟩
  · exact False.elim (no (fit_language ord sub e _ v le_rfl (Nat.add_le_add_left le _)))

theorem positive_gap {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) :
    ∃ H : Tree Bool → Prop, UpwardBits H ∧ Recognizes J H ∧ Minimum H J.width ∧
      PositiveLetter (larger J) H ∧ (PositiveLetter J H ↔ Halts M) ∧
      (PositiveMinimum H J.width ↔ Halts M) ∧
      (PositiveMinimum H (J.width+1) ↔ ¬ Halts M) := by
  obtain ⟨D,f,C,ok,bad⟩ := both_certificates width (signed_regular J M)
  let P := codedBit (exposed (J := J) (prescribed J M) C)
  let H := selectRoots P (positiveGame J)
  have high : PositiveLetter (larger J) H := select_positive.mpr
    ⟨coded_positive (exposed_upper width (prescribed_test width M) ok (forced_disjoint J M)),
      letter_order.mp (ordered_widen (letter_order.mpr (game_positive J)))⟩
  have ordinary : Recognizes J H := select_ordinary.mpr
    ⟨coded_ordinary (exposed_ordinary width (prescribed_test width M) ok bad (forced_disjoint J M)),
      ordered_forget (letter_order.mpr (game_positive J))⟩
  have no : ¬ Recognizes (up J) H := fun t => game_strict J (select_ordinary.mp t).2
  have eq : PositiveLetter J H ↔ Halts M := select_positive.trans
    ((and_iff_left (game_positive J)).trans (positive_machine_iff width M C ok).2)
  have low : ∀ m < J.width, ¬ AtMost H m := fun _ lt t => no (fewer t lt)
  have fit : PositiveCount H J.width ↔ Halts M :=
    ⟨fun h => eq.mp (positive_fit h no),fun h => positive_count (eq.mpr h)⟩
  refine ⟨H,positive_increases high,ordinary,⟨count_bound ordinary,low⟩,high,eq,
    ⟨fun m => fit.mp m.1,fun h => ⟨fit.mpr h,fun i lt t => low i lt (ordinary_count t)⟩⟩,
    ⟨fun m h => m.2 _ (Nat.lt_succ_self _) (fit.mpr h),fun n => ⟨positive_count high,?_⟩⟩⟩
  intro i lt p
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|l
  · exact n (fit.mp p)
  · exact low _ l (ordinary_count p)

end Index
