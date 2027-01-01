module
public import Index.CompilerOrder
public import Index.Unfolding
@[expose] public section
namespace Index
variable {J : Band} {A B Q : Type}

def remember (D : Test J (Bool × A) Q) : Test J A (Bool × Q) where
  delta q a P := D.delta q.2 (q.1,a) (fun z => P (z.1,(z.1,z.2.1),z.2.2))
  mono _ _ _ _ h := D.mono _ _ _ _ (fun _ => h _)

theorem remember_exact (D : Test J (Bool × A) Q) (q : Q) (t : Tree A) :
    Accept (remember D) (false,q) t ↔ Accept D q (directed t) := by
  let f := fun z : Pos Q => (z.1,z.1.headD false,z.2)
  have inj : Function.Injective f := by
    intro x y h
    exact Prod.ext (congrArg (fun z : Pos (Bool × Q) => z.1) h) (congrArg (fun z : Pos (Bool × Q) => z.2.2) h)
  exact embed (H := run (remember D) t) (run_bound D (directed t)) f inj
    (fun _ _ => Iff.rfl) ([],q)

variable (L : Alphabet A) (off : B)

noncomputable def frameTrace (p : Mu J Unit B Empty) (t : Tree (A × B)) : Prop :=
  interp (encodeFrame L (treeSystem t) off) p Empty.elim (original L [])

theorem frame_pull_order (R : B → B → Prop) (p : Mu J Unit B Empty)
    (n : p.ranked Empty.elim) (pos : p.positive R) :
    OrderedLanguage (varyBit R) J (frameTrace L off p) := by
  obtain ⟨Q,f,D,q,m,e⟩ := from_ordered _ (unrollMu p)
    ((unroll_number _ _).mpr n) (unroll_order R p pos)
  refine ⟨_,inferInstance,remember (collapse D (unfoldLayout L off)),(false,q),?_,fun t => ?_⟩
  · rintro ⟨d,r⟩ ⟨a,x⟩ ⟨a',y⟩ ⟨h,k⟩ P
    change a = a' at h
    subst a'
    exact m r (true,x) (true,y) ⟨rfl,k⟩ _
  · rw [remember_exact,collapse_exact,e]
    exact unfold_formula L off t p

theorem frame_pull (p : Mu J Unit B Empty) (n : p.ranked Empty.elim) :
    Recognizes J (frameTrace L off p) := by
  obtain ⟨Q,f,D,q,e⟩ := from_modal (J := J) (L := fun t => meaning t (unrollMu p) Empty.elim [])
    ⟨unrollMu p,(unroll_number _ _).mpr n,fun _ => Iff.rfl⟩
  refine ⟨_,inferInstance,remember (collapse D (unfoldLayout L off)),(false,q),fun t => ?_⟩
  rw [remember_exact,collapse_exact,e]
  exact unfold_formula L off t p

-- Any valuation of additional letters can be fixed to a constant off.
theorem unmarked_pull (p : Mu J Unit B Empty) (n : p.ranked Empty.elim) :
    Recognizes J (fun t : Tree Bool => frameTrace boolTags off p (fun u => (t u,off))) := by
  obtain ⟨Q,f,D,q,e⟩ := frame_pull boolTags off p n
  exact ⟨Q,f,pull D (fun a => (a,off)),q,fun t => e (fun u => (t u,off))⟩

def Canonical (J : Band) (H : Tree Bool → Prop) :=
  ∃ p : Mu J Unit Unit Empty, p.ranked Empty.elim ∧
    ∀ t, interp (unmarkedTree t) p Empty.elim (original boolTags []) ↔ H t

theorem canonical_iff (H : Tree Bool → Prop) : Canonical J H ↔ Recognizes J H := by
  constructor
  · rintro ⟨p,n,h⟩
    exact iff_language (unmarked_pull () p n) h
  · intro h
    obtain ⟨p,n,e⟩ := no_letters h
    exact ⟨p,n,fun t => (e t).2⟩

theorem encoded_hardness {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) :
    ∃ H : Tree Bool → Prop, Canonical (larger J) H ∧ Canonical (larger (up J)) H ∧
      ¬ Canonical (up J) H ∧ (Canonical J H ↔ Halts M) ∧
      (∀ K : Band, K.width < J.width → ¬ Canonical K H) ∧
      ∀ K : Band, K.width = J.width → Canonical K H → Halts M := by
  obtain ⟨H,a,b,n,h,r,s⟩ := both_intervals width M
  refine ⟨H,(canonical_iff _).mpr a,(canonical_iff _).mpr b,fun v => n ((canonical_iff _).mp v),
    (canonical_iff _).trans h,fun K lt u => n (fewer (count_bound ((canonical_iff _).mp u)) lt),?_⟩
  intro K eq u
  by_contra z
  exact ((s.mpr z).2 K.width (by omega)) (count_bound ((canonical_iff _).mp u))

end Index
