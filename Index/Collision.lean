module
public import Index.SecondBand
public import Index.Promise
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {A D Q : Type} [Fintype A] [Fintype D]
  {U : Tree A → Prop} {V : Bool → Tree A → Prop}

def justRoot (u : Addr) : Bool := decide (u = [])

noncomputable def twoSlots (D : Type) (a b : A) (l h g : Board J) (r : Bool)
    (i : Bit A D) : Board J :=
  if r then (if i = .inl a then h else if i = .inl b then g else l) else l

noncomputable def pairLayout (D : Type) [Fintype D] (a b : A) (l h g : Board J) :
    Layout Bool (Letter J) :=
  ⟨fun _ => pad J,fun _ => pad J,
    fun r => hub (pad J) (twoSlots D a b l h g r) Finset.univ.toList⟩

theorem pair_signal (a b : A) {l h : Board J} (lose : ¬ W l) (win : W h)
    (g : Board J) (u : Addr) (i : Bit A D) :
    bitAt (encode (pairLayout D a b l h g) justRoot) u i ↔
    u = [] ∧ (i = .inl a ∨ i = .inl b ∧ W g) := by
  unfold bitAt
  rw [encode_side]
  simp only [pairLayout,probe_hub _ _ _ _ (by simp : i ∈ Finset.univ.toList),
    twoSlots,justRoot,decide_eq_true_eq]
  split_ifs <;> simp_all

theorem pair_answer (C : Certificates A D V) {a b : A} (ne : a ≠ b)
    {l h : Board J} (lose : ¬ W l) (win : W h) (g : Board J) :
    decoder U C (encode (pairLayout D a b l h g) justRoot) =
      if W g then .top else .bottom := by
  let t := encode (pairLayout D a b l h g) justRoot
  let s := unpack A D t
  have first : ∀ u i, s.baseBits u i ↔ u = [] ∧ (i = a ∨ i = b ∧ W g) := by
    intro u i
    simpa only [s,t,unpack,Sum.inl.injEq] using pair_signal a b lose win g u (.inl i : Bit A D)
  have empty : ∀ j u i, ¬ s.certBits j u i := by
    intro j u i hi
    have z := (pair_signal a b lose win g u (.inr (j,i) : Bit A D)).mp hi
    simp at z
  have baseNo : ¬ BaseOK U s := by
    rintro ⟨x,m,_⟩
    exact List.cons_ne_nil _ _ ((first _ _).mp (m [true])).1
  have certNo : ¬ CertOK C s := by
    intro ok
    obtain ⟨x,m,_⟩ := ok false
    exact empty false [] _ (m [])
  have clash : Clash s ↔ W g := by
    constructor
    · rintro (⟨u,i,j,p,q,r⟩|⟨i,u,d,_,p,_⟩)
      · rcases ((first u i).mp p).2 with rfl|z
        · rcases ((first u j).mp q).2 with e|w
          · exact False.elim (r e.symm)
          · exact w.2
        · exact z.2
      · exact False.elim (empty i u d p)
    · intro y
      exact Or.inl ⟨[],a,b,(first _ _).mpr ⟨rfl,.inl rfl⟩,
        (first _ _).mpr ⟨rfl,.inr ⟨rfl,y⟩⟩,ne⟩
  change decode U C s = _
  simp only [decode,clash,baseNo,certNo,ite_false]

def rootLayout (s : Board J) : Layout Bool (Letter J) :=
  ⟨fun r => (!r,base J),fun _ => pad J,fun _ => s⟩

theorem root_answer (read : Board J → Value) (s : Board J) (p : Prop) [Decidable p]
    (answer : read s = if p then .top else .bottom) :
    total read (encode (rootLayout s) justRoot) ↔ p := by
  have adam : ∀ u, (skeleton (encode (rootLayout s) justRoot) u).1 = false ↔ u = [] := by
    intro u
    simp [skeleton,encode_head,rootLayout,justRoot]
  have side : ∀ u, read (subtree (encode (rootLayout s) justRoot) (true::slot u)) =
      if p then .top else .bottom := by
    intro u
    rw [encode_side]
    exact answer
  constructor
  · intro z
    have y := z.1 [] ((adam _).mpr rfl)
    by_contra n
    exact y ((side []).trans (ite_eq_right n))
  · intro y
    exact ⟨fun u _ => fun e => by have bad := ((side u).trans (ite_eq_left y)).symm.trans e; contradiction,
      Or.inl ⟨[],(adam _).mpr rfl,(side []).trans (ite_eq_left y)⟩⟩

theorem layout_order (B : Test K (Letter J) Q) (x y : Layout Bool (Letter J))
    (head : x.head = y.head) (mid : x.mid = y.mid)
    (side : ∀ i, VectorLE B (x.side i) (y.side i)) :
    VectorLE B (encode x justRoot) (encode y justRoot) := by
  intro q
  rw [← collapse_exact,← collapse_exact]
  apply increasing
  rintro ⟨u,r⟩ P
  simp only [run,collapse,head,mid]
  apply B.mono
  intro z
  split
  · exact side _ _
  · exact id

theorem hub_order {I : Type} (a : Letter J) (B : Test K (Letter J) Q) (x y : I → Board J)
    (m : ∀ i q, Accept B q (x i) → Accept B q (y i)) (l : List I) :
    ∀ q, Accept B q (hub a x l) → Accept B q (hub a y l) := by
  induction l with
  | nil => exact fun _ => id
  | cons i l ih =>
    intro q
    rw [hub,hub,join_exact,join_exact]
    apply B.mono
    intro z
    split
    · exact ih _
    · exact m _ _

theorem collision_lower (C : Certificates A D V) {a b : A} (ne : a ≠ b)
    (test : Recognizes K (total (J := J) (decoder U C))) :
    Recognizes K (fun g : Board J => W g) := by
  obtain ⟨Q,f,B,q,eq⟩ := test
  obtain ⟨l,h,lose,win,_⟩ := simultaneous (fun _ : Unit => (⟨fun _ _ _ => True,
    fun _ _ _ _ _ => id⟩ : Machine J Unit))
  let s := fun g => encode (pairLayout D a b l h g) justRoot
  let x := fun g => encode (rootLayout (s g)) justRoot
  have ans : ∀ g, Accept B q (x g) ↔ W g :=
    fun g => (eq _).trans (root_answer _ _ _ (pair_answer C ne lose win g))
  have lift : ∀ g k, VectorLE B g k → VectorLE B (x g) (x k) := by
    intro g k le
    apply layout_order B (rootLayout (s g)) (rootLayout (s k)) rfl rfl
    intro _
    apply layout_order B (pairLayout D a b l h g) (pairLayout D a b l h k) rfl rfl
    intro r
    refine hub_order (pad J) B (twoSlots D a b l h g r) (twoSlots D a b l h k r) ?_ Finset.univ.toList
    intro i z
    simp only [twoSlots]
    split_ifs <;> first | exact id | exact le _
  let P : Positive Q := {
    fn := fun v => ∃ g, W g ∧ ∀ r, Accept B r g → v r
    mono := fun _ _ m ⟨g,w,p⟩ => ⟨g,w,fun r e => m r (p r e)⟩ }
  refine ⟨_,inferInstance,rootTest B P,none,fun g => ?_⟩
  rw [root_exact]
  exact ⟨fun ⟨k,w,le⟩ => (ans g).mp (lift k g le q ((ans k).mpr w)),
    fun w => ⟨g,w,fun _ => id⟩⟩

theorem both_intervals {G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) :
    ∃ L : Tree Bool → Prop, Recognizes (larger J) L ∧ Recognizes (larger (up J)) L ∧
      ¬ Recognizes (up J) L ∧ (Recognizes J L ↔ Halts M) ∧
      (Minimum L J.width ↔ Halts M) ∧ (Minimum L (J.width+1) ↔ ¬ Halts M) := by
  let U := prescribed J M
  obtain ⟨D,fin,C,ok⟩ := checked_certificates width (signed_regular J M)
  have test := prescribed_test width M
  have : Nonempty (Letter J) := ⟨pad J⟩
  let P := total (J := J) (decoder U C)
  let L := fun t => P (binary (Letter J) t)
  have high : Recognizes (larger J) L := (binary_iff P _).mpr (total_wider width test ok)
  have other : Recognizes (larger (up J)) L := (binary_iff P _).mpr (total_second width test ok)
  have no : ¬ Recognizes (up J) L := by
    intro a
    apply shift_exclusion J
    exact collision_lower C (U := U)
      (show (false,base J) ≠ (true,base J) by simp) ((binary_iff P _).mp a)
  have iffJ : Recognizes J L ↔ Halts M :=
    (binary_iff P _).trans ((total_iff width test ok (forced_sub J M) (forced_disjoint J M)).trans
      (prescribed_iff width M))
  have low : ∀ m < J.width, ¬ AtMost L m := fun _ lt p => no (fewer p lt)
  have fit : AtMost L J.width ↔ Halts M :=
    ⟨fun h => iffJ.mp ((either_band (J := J) h).resolve_right no),
      fun h => count_bound (iffJ.mpr h)⟩
  refine ⟨L,high,other,no,iffJ,⟨fun m => fit.mp m.1,fun h => ⟨fit.mpr h,low⟩⟩,
    ⟨fun m h => m.2 _ (Nat.lt_succ_self _) (fit.mpr h),fun n => ⟨count_bound high,?_⟩⟩⟩
  intro i lt p
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|l
  · exact n (fit.mp p)
  · exact low _ l p

end Index
