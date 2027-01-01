module
public import Index.UnaryTranslation
@[expose] public section
namespace Index
namespace LinearFrame
open scoped Classical
open PrefixTopology SerialProof
set_option maxHeartbeats 1200000
variable {J : Band} {A Q X V : Type}

def orbit (f : X → X) (x : X) : ℕ → X
  | 0 => x
  | i+1 => f (orbit f x i)

noncomputable def sequence (M : Frame Unit A X) (f : X → X) (x : X) : ℕ → Symbol A :=
  (flagged M f).label ∘ orbit f x

variable {M : Frame Unit A X} {f : X → X}

theorem flagged_bisim (M : Frame Unit A X) (f : X → X) (x : X) :
    Bisim (⟨levels (sequence M f x),treeEdges⟩ : Frame Bool (Symbol A) Addr)
      (flagged M f) (fun u y => y = orbit f x u.length) := by
  refine ⟨by rintro u _ rfl; rfl,?_,?_⟩
  · rintro u _ rfl d _ rfl
    exact ⟨_,rfl,rfl⟩
  · rintro u _ rfl d _ rfl
    exact ⟨_,rfl,rfl⟩

theorem via_word (m : Step M f) (x : X) (a : Symbol A) :
    Bisim (slotTree listUnit (comb (sequence M f x) a)) M
      (fun u y => ∃ i, u = spineAt i ∧ y = orbit f x i) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ _ ⟨i,rfl,rfl⟩
    change (comb _ a (spineAt i)).1 = _
    rw [read_spine]
    rfl
  · rintro _ _ ⟨i,rfl,rfl⟩ ⟨⟩ _ ⟨⟨⟩,b,rfl⟩
    rw [read_spine] at b
    obtain ⟨y,l⟩ := (show hasNext M (orbit f x i) from of_decide_eq_true b)
    exact ⟨y,l,i+1,rfl,m.1 _ _ l⟩
  · rintro _ _ ⟨i,rfl,rfl⟩ ⟨⟩ y h
    refine ⟨spineAt (i+1),⟨(),?_,rfl⟩,i+1,rfl,m.1 _ _ h⟩
    rw [read_spine]
    exact decide_eq_true (show hasNext M (orbit f x i) from ⟨y,h⟩)

def UpToOne (M : Frame Unit A X) := ∀ x y z, M.edge () x y → M.edge () x z → y = z

theorem one_slot : UpToOne M ↔ Slots Unit M := by
  constructor
  · intro h
    have e (x : X) : ∃ y, ∀ z, M.edge () x z → z = y := by
      by_cases a : hasNext M x
      · obtain ⟨y,w⟩ := a
        exact ⟨y,fun z m => h _ _ _ m w⟩
      exact ⟨x,fun z m => (a ⟨z,m⟩).elim⟩
    choose u w using e
    exact ⟨fun x _ => u x,fun x y m => ⟨(),w x y m⟩⟩
  · rintro ⟨g,h⟩ x y z a b
    obtain ⟨⟨⟩,i⟩ := h x y a
    obtain ⟨⟨⟩,j⟩ := h x z b
    exact i.trans j.symm

def MonoAt (fin : Bool) (p : Mu J Unit A Empty) (R : A → A → Prop) :=
  ∀ (Y : Type) (M N : Frame Unit A Y), UpToOne M → (fin = true → Finite Y) → M.edge = N.edge →
    (∀ x, R (M.label x) (N.label x)) → ∀ x, interp M p Empty.elim x → interp N p Empty.elim x

theorem monotone_all {p : Mu J Unit A Empty} {R : A → A → Prop} (n : p.ranked Empty.elim)
    (h : MonoAt true p R) : MonoAt false p R := by
  let Y := {z : A × A // R z.1 z.2}
  let l := fun z : Y => z.val.1
  let r := fun z : Y => z.val.2
  have g : SlotImplies listUnit (mapAtoms l p) (mapAtoms r p) := by
    by_contra bad
    obtain ⟨Z,a,W,x,s,u,v⟩ := finite_slot_failure listUnit
      ((map_rank _ _ _).mpr n) ((map_rank _ _ _).mpr n) bad
    rw [map_interp] at u v
    exact v (h Z (mapFrame l W) (mapFrame r W) (one_slot.mpr s)
      (fun _ => inferInstance) rfl (fun y => (W.label y).property) x u)
  intro Z P N a _ e inc x
  let T : Frame Unit Y Z := ⟨fun y => ⟨(P.label y,N.label y),inc y⟩,P.edge⟩
  have m := slot_implies listUnit g T (one_slot.mp a) x
  rw [map_interp,map_interp] at m
  have eq : mapFrame r T = N := by
    change (⟨N.label,P.edge⟩ : Frame Unit A Z) = N
    rw [e]
  rw [eq] at m
  exact m

theorem compare_words {p : Mu J Unit A Empty} {R : A → A → Prop} (h : MonoAt false p R)
    (a : Symbol A) (r : R a.1 a.1) {z w : ℕ → Symbol A} (le : ∀ i, grows R (z i) (w i)) :
    interp (slotTree listUnit (comb z a)) p Empty.elim [] →
    interp (slotTree listUnit (comb w a)) p Empty.elim [] := by
  have l (x : Addr) : grows R (comb z a x) (comb w a x) := by
    unfold comb
    split
    · exact ⟨r,rfl⟩
    · exact le _
  apply h Addr (slotTree listUnit (comb z a)) (slotTree listUnit (comb w a))
    (one_slot.mpr (graph_slots _ _ _)) (by simp) _ (fun y => (l y).1)
  funext d u v
  simp only [slotTree,slotGraph,(l u).2]

end LinearFrame
end Index
