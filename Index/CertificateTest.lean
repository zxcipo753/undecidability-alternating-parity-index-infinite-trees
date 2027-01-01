module
public import Index.TrackTests
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {A D Q : Type}

abbrev Watch (K : Band) (Q : Type) := Option (Q × Color K)

def localRule (B : Test K A Q) (letter : D → A) (row : D → Advice K Q)
    (s : D) (q : Q) :=
  (row s q).1 → B.delta q (letter s) (row s q).2

def marked (a : Pair J true) (k l : Color K) :=
  if color K k = color K l then a.high else a.low

def traceTest (B : Test K A Q) (letter : D → A) (row : D → Advice K Q)
    (a : Pair J true) : Test J D (Watch K Q) where
  delta x s P :=
    (x = none → (∀ q, localRule B letter row s q) ∧
      (∀ i, P (i,none,a.low)) ∧
      (∀ q, (row s q).1 → ∀ w, (row s q).2 w →
        P (w.1,some (w.2.1,w.2.2),a.low))) ∧
    (∀ q k, (x = none ∨ x = some (q,k)) → EvenP (color K k) = false →
      (row s q).1 → ∀ w, (row s q).2 w → color K w.2.2 ≤ color K k →
        P (w.1,some (w.2.1,k),marked a w.2.2 k)) ∧
    (∀ q k, x = some (q,k) → (row s q).1)
  mono _ _ _ _ m h :=
    ⟨fun n => ⟨(h.1 n).1,fun i => m _ ((h.1 n).2.1 i),
      fun q l w e => m _ ((h.1 n).2.2 q l w e)⟩,
     fun q k p o l w e r => m _ (h.2.1 q k p o l w e r),h.2.2⟩



def letter_test (J : Band) (P : D → Prop) : Test J D Unit where
  delta _ s _ := P s
  mono _ _ _ _ _ := id

theorem root_letter (J : Band) (P : D → Prop) : Recognizes J (fun t => P (t [])) := by
  refine ⟨Unit,inferInstance,letter_test J P,(),fun t => ?_⟩
  exact one_step (run_bound (letter_test J P) t) ([],())

variable {a : Pair J true} {B : Test K A Q} {letter : D → A}
    {row : D → Advice K Q} {t : Tree D} {q : Q}

theorem check_trace (adj : color J a.high = color J a.low+1)
    (init : (row (t []) q).1)
    (h : Accept (traceTest B letter row a) none t) :
    Verified B q (letter ∘ t) (row ∘ t) := by
  obtain ⟨R,r⟩ := h
  have active : ∀ u, R.dom (u,none) := by
    intro u
    induction u with
    | nil => exact r
    | cons i u ih =>
      have p : (run (traceTest B letter row a) t).step (u,none) (R.edge (u,none)) := R.play _ ih
      exact R.stay _ _ _ ((p.1 rfl).2.1 i)
  have act := fun u => (show (run (traceTest B letter row a) t).step (u,none) (R.edge (u,none))
    from R.play _ (active u))
  refine ⟨init,fun x => ((act x.1).1 rfl).1 x.2,?_,?_⟩
  · rintro x _ _ ⟨m,w,e,rfl,rfl⟩
    have z := R.stay _ _ _ (((act x.1).1 rfl).2.2 x.2 m w e)
    have l : (run (traceTest B letter row a) t).step
        (w.1::x.1,some (w.2.1,w.2.2)) (R.edge (w.1::x.1,some (w.2.1,w.2.2))) := R.play _ z
    exact l.2.2 _ _ rfl
  · intro p c path
    choose w ok using fun i => (path i).2
    have bd : ∀ i, c i ≤ K.lo+K.width := by
      intro i; rw [(ok i).2.1]
      exact Nat.add_le_add_left (w i).2.2.isLt.le _
    obtain ⟨v,pk⟩ := peak_exists bd
    by_cases even : EvenP v = true
    · exact ⟨v,pk,even⟩
    obtain ⟨⟨n,le⟩,hit⟩ := pk
    obtain ⟨j,_,eq⟩ := hit n
    let k := (w j).2.2
    have kv : color K k = v := (ok j).2.1.symm.trans eq
    have odd : EvenP (color K k) = false := by rw [kv]; simpa using even
    let z := fun i => ((p i).1,(some ((p i).2,k) : Watch K Q))
    let col := fun i => color J (marked a (w i).2.2 k)
    have step : ∀ i ≥ n, ∀ x, R.dom ((p i).1,x) → (x = none ∨ x = some ((p i).2,k)) →
        R.edge ((p i).1,x) (col i) (z (i+1)) := by
      intro i l x d u
      have e : (run (traceTest B letter row a) t).step ((p i).1,x) (R.edge ((p i).1,x)) :=
        R.play _ d
      have b : color K (w i).2.2 ≤ color K k := by rw [← (ok i).2.1,kv]; exact le i l
      unfold z
      rw [(ok i).2.2]
      exact e.2.1 (p i).2 k u odd (path i).1 (w i) (ok i).1 b
    have dom : ∀ i ≥ n+1, R.dom (z i) := by
      intro i l
      induction i,l using Nat.le_induction with
      | base => exact R.stay _ _ _ (step n le_rfl none (active _) (Or.inl rfl))
      | succ i l ih => exact R.stay _ _ _ (step i (by omega) _ ih (Or.inr rfl))
    let m := n+1
    have good := R.parity (fun i => z (m+i)) (fun i => col (m+i))
      (fun i => step (m+i) (by unfold m; omega) _ (dom _ (by unfold m; omega)) (Or.inr rfl))
    have two : ∀ i, col i = color J a.low ∨ col i = color J a.high := by
      intro i; unfold col marked; split <;> simp
    have inf : Often (fun i => col i = color J a.high) := by
      intro i
      obtain ⟨b,l,e⟩ := hit i
      have t' := (ok b).2.1.symm.trans (e.trans kv.symm)
      exact ⟨b,l,by simp [col,marked,t']⟩
    exact False.elim (Bool.false_ne_true
      (good_unique ((high_often a adj two).mpr inf) ((good_tail m).mp good)))

def traceEdge (a : Pair J true) (w : Tree (Advice K Q)) (x : Pos (Watch K Q))
    (c : ℕ) (y : Pos (Watch K Q)) :=
  (x.2 = none ∧ c = color J a.low ∧
    (y.2 = none ∨ ∃ r k, y.2 = some (r,k) ∧ Enabled w (y.1,r))) ∨
  ∃ r k s l, (x.2 = none ∨ x.2 = some (r,k)) ∧ EvenP (color K k) = false ∧
    y.2 = some (s,k) ∧ Follow w (x.1,r) (color K l) (y.1,s) ∧
    color K l ≤ color K k ∧ c = color J (marked a l k)

theorem trace_parity {w : Tree (Advice K Q)}
    (win : ∀ (p : ℕ → Pos Q) c, (∀ i, Follow w (p i) (c i) (p (i+1))) → Good true c)
    (p : ℕ → Pos (Watch K Q)) (c : ℕ → ℕ) (path : ∀ i, traceEdge a w (p i) (c i) (p (i+1))) :
    Good true c := by
  by_cases hit : ∃ n r k, (p n).2 = some (r,k)
  · obtain ⟨n,r,k,start⟩ := hit
    have next : ∀ i r, (p i).2 = some (r,k) →
        ∃ s l, (p (i+1)).2 = some (s,k) ∧ EvenP (color K k) = false ∧
          Follow w ((p i).1,r) (color K l) ((p (i+1)).1,s) ∧
          color K l ≤ color K k ∧ c i = color J (marked a l k) := by
      intro i x h
      rcases path i with ⟨l,_⟩|⟨r',k',s,l,o,t,y,f,z⟩
      · rw [h] at l; contradiction
      · have e := o.resolve_left (by simp [h])
        rw [h] at e
        cases e
        exact ⟨s,l,y,t,f,z⟩
    have tail : ∀ i, ∃ x, (p (n+i)).2 = some (x,k) := by
      intro i
      induction i with
      | zero => exact ⟨_,start⟩
      | succ i ih =>
        obtain ⟨x,h⟩ := ih
        obtain ⟨y,_,l,_⟩ := next _ _ h
        exact ⟨y,l⟩
    choose q h using tail
    have steps : ∀ i, ∃ l, EvenP (color K k) = false ∧
        Follow w ((p (n+i)).1,q i) (color K l) ((p (n+(i+1))).1,q (i+1)) ∧
        color K l ≤ color K k ∧ c (n+i) = color J (marked a l k) := by
      intro i
      obtain ⟨y,l,e,t,f,z⟩ := next _ _ (h i)
      have eq : q (i+1) = y := congrArg Prod.fst (Option.some.inj ((h (i+1)).symm.trans e))
      rw [eq]
      exact ⟨l,t,f,z⟩
    choose l z using steps
    have good := win (fun i => ((p (n+i)).1,q i)) (fun i => color K (l i)) (fun i => (z i).2.1)
    have no : ¬ Often (fun i => color K (l i) = color K k) := fun m =>
      Bool.false_ne_true (good_unique (u := fun i => color K (l i))
        ⟨_,⟨⟨0,fun i _ => (z i).2.2.1⟩,m⟩,(z 0).1⟩ good)
    obtain ⟨m,d⟩ := no_often no
    apply (good_tail (n+m)).mp
    have eq : ∀ i, c (n+m+i) = color J a.low := by
      intro i
      rw [Nat.add_assoc,(z (m+i)).2.2.2,marked,ite_eq_right (d _ (by omega))]
    exact ⟨_,⟨⟨0,fun i _ => (eq i).le⟩,fun i => ⟨i,le_rfl,eq i⟩⟩,a.sign⟩
  · have eq : ∀ i, c i = color J a.low := by
      intro i
      rcases path i with ⟨_,e,_⟩|⟨_,_,_,_,_,_,y,_⟩
      · exact e
      · exact False.elim (hit ⟨_,_,_,y⟩)
    exact ⟨_,⟨⟨0,fun i _ => (eq i).le⟩,fun i => ⟨i,le_rfl,eq i⟩⟩,a.sign⟩



theorem build_trace (v : Verified B q (letter ∘ t) (row ∘ t)) :
    Accept (traceTest B letter row a) none t := by
  let w := row ∘ t
  let Dm := fun x : Pos (Watch K Q) => ∀ r k, x.2 = some (r,k) → Enabled w (x.1,r)
  refine ⟨⟨Dm,traceEdge a w,?_,?_,trace_parity v.2.2.2⟩,by simp [Dm]⟩
  · intro x h
    refine ⟨fun n => ⟨fun r => v.2.1 (x.1,r),?_,?_⟩,?_,h⟩
    · exact fun _ => Or.inl ⟨n,rfl,Or.inl rfl⟩
    · intro r m z e
      have l : Enabled w (z.1::x.1,z.2.1) :=
        v.2.2.1 (x.1,r) (color K z.2.2) _ ⟨m,z,e,rfl,rfl⟩
      exact Or.inl ⟨n,rfl,Or.inr ⟨_,_,rfl,l⟩⟩
    · intro r k p o m z e l
      exact Or.inr ⟨r,k,_,z.2.2,p,o,rfl,⟨m,z,e,rfl,rfl⟩,l,rfl⟩
  · intro x c y edge s k h
    rcases edge with ⟨_,_,n|⟨r,l,e,z⟩⟩|⟨r,l,q',i,_,_,e,f,_⟩
    · rw [n] at h; contradiction
    · rw [h] at e
      cases e
      exact z
    · rw [h] at e
      cases e
      exact v.2.2.1 _ _ _ f

theorem verified_test [Fintype Q] (width : 3 ≤ J.width)
    (B : Test K A Q) (q : Q) (letter : D → A) (row : D → Advice K Q) :
    Recognizes J (fun t => Verified B q (letter ∘ t) (row ∘ t)) := by
  obtain ⟨a,adj⟩ := adjacent_pair width true
  have h : Recognizes J (Accept (traceTest B letter row a) none) :=
    ⟨Watch K Q,inferInstance,traceTest B letter row a,none,fun _ => Iff.rfl⟩
  exact iff_language (inter (root_letter J (fun d => (row d q).1)) h)
    (fun _ => ⟨fun e => check_trace adj e.1 e.2,fun e => ⟨e.1,build_trace e⟩⟩)

theorem checked_certificates [Fintype A] {V : Bool → Tree A → Prop}
    (width : 3 ≤ J.width) (reg : ∀ i, Regular (V i)) :
    ∃ (D : Type) (_ : Fintype D) (C : Certificates A D V), ∀ i, Recognizes J (C.correct i) := by
  classical
  unfold Regular Recognizes at reg
  choose K S fin B q ok using reg
  exact ⟨Tape A K S,inferInstance,certify K B q ok,
    fun i => verified_test width (B i) (q i) Prod.fst (fun t : Tape A K S => t.2 i)⟩

end Index
