module
public import Index.BitFrames
@[expose] public section
namespace Index
variable {A X : Type} {J : Band}

theorem serial_increase (p : Mu J Bool (A × Bool) Empty)
    (h : ∀ (Y : Type) (M N : Frame Bool (A × Bool) Y), serial M → M.edge = N.edge →
      (∀ y, varyBit (· ≤ ·) (M.label y) (N.label y)) →
      ∀ y, interp M p Empty.elim y → interp N p Empty.elim y)
    (M N : Frame Bool (A × Bool) X) (edges : M.edge = N.edge)
    (inc : ∀ x, varyBit (· ≤ ·) (M.label x) (N.label x))
    (x : X) (ok : (serialBody M).gfp x) :
    interp M p Empty.elim x → interp N p Empty.elim x := by
  obtain ⟨s,b⟩ := serial_restrict M
  let U := (serialBody M).gfp
  have e : (restrictFrame M U).edge = (restrictFrame N U).edge := by
    simp only [restrictFrame,edges]
  have d : Bisim (restrictFrame N U) N (fun z y => z.val = y) := by
    constructor
    · rintro _ _ rfl; rfl
    · rintro _ _ rfl i u g; exact ⟨u.val,g,rfl⟩
    · rintro w _ rfl i y g
      exact ⟨⟨y,(serial_step M w.property).2 i y (edges.symm ▸ g)⟩,g,rfl⟩
  let z : Subtype U := ⟨x,ok⟩
  intro w
  exact (bisim_closed d p (x := z) rfl).mp (h _ _ _ s e (fun i => inc i.val) z
    ((bisim_closed b p (x := z) rfl).mpr w))

theorem fixed_local (M N : Frame Unit Bool X) (e : M.edge = N.edge)
    (p : Local Bool) (h : p.up (fun _ _ => True)) (x : X) :
    p.holds M x ↔ p.holds N x := by
  let f := Local.form (J := (⟨0,2,le_rfl⟩ : Band)) (V := Empty) p
  have a : f.positive (fun _ _ => True) := local_positive _ p h
  have z : interp M f Empty.elim x ↔ interp N f Empty.elim x :=
    ⟨positive_interp _ _ _ e (fun _ => trivial) f a Empty.elim x,
      positive_interp _ _ _ e.symm (fun _ => trivial) f a Empty.elim x⟩
  exact (local_form_exact (J := ⟨0,2,le_rfl⟩) M p Empty.elim x).symm.trans
    (z.trans (local_form_exact N p Empty.elim x))

theorem read_fixed (M N : Frame Unit Bool X) (e : M.edge = N.edge) (x : X)
    (d : Bool × A) (k : ℕ) (l : List (Bool × A)) :
    readTag M x d k l = readTag N x d k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l i =>
    have h := fixed_local M N e (.dia (heightTest k)) (height_constant _ k).1 x
    rw [readTag,readTag,i]
    split_ifs <;> tauto

theorem unlabel_increases (L : Alphabet A) (p : Mu J Bool (A × Bool) Empty)
    (h : ∀ (Y : Type) (M N : Frame Bool (A × Bool) Y), serial M → M.edge = N.edge →
      (∀ y, varyBit (· ≤ ·) (M.label y) (N.label y)) →
      ∀ y, interp M p Empty.elim y → interp N p Empty.elim y)
    (M N : Frame Unit Bool X) (e : M.edge = N.edge) (inc : ∀ x, M.label x ≤ N.label x) (x : X) :
    interp M (unlabel L p) Empty.elim x → interp N (unlabel L p) Empty.elim x := by
  have edges : (decodeFrame L M).edge = (decodeFrame L N).edge := by
    funext d i j
    have f := fixed_local M N e (incoming L d) (incoming_constant _ L d).1 j
    simp only [decodeFrame,e,f]
  have guard : serialBody (decodeFrame L M) = serialBody (decodeFrame L N) := by
    apply OrderHom.ext
    funext u
    simp only [serialBody,OrderHom.coe_mk,edges]
    rfl
  rw [unlabel_exact,unlabel_exact]
  rintro ⟨live,ok,w⟩
  exact ⟨(fixed_local _ _ e _ (live_constant _ _).1 x).mp live,guard ▸ ok,
    serial_increase p h _ _ edges (fun i =>
      ⟨congrArg Prod.snd (read_fixed M N e i _ _ _),inc i⟩) x ok w⟩

theorem ordinary_obstruction {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) (no : ¬ Halts M) :
    ∃ p : Mu (larger J) Unit Unit Empty, p.ranked Empty.elim ∧
      ∀ K : Band, K.width ≤ J.width → ∀ q : Mu K Unit Unit Empty, q.ranked Empty.elim →
        ∃ (Y : Type) (N : Frame Unit Unit Y) (x : Y), degreeTwo N ∧
          ¬ (interp N q Empty.elim x ↔ interp N p Empty.elim x) := by
  obtain ⟨H,⟨p,r,e⟩,_,_,_,lo,atWidth⟩ := encoded_hardness width M
  refine ⟨p,r,fun K le q n => ?_⟩
  by_contra! eq
  have h : Canonical K H := ⟨q,n,fun t => (eq _ (unmarkedTree t) (original boolTags [])
    (encoded_degree _ _ _)).trans (e t)⟩
  rcases le.eq_or_lt with a|a
  · exact no (atWidth K a h)
  · exact lo K a h

end Index
