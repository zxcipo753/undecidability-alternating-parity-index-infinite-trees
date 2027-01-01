module
public import Index.SerialSlots
@[expose] public section
namespace Index
open scoped Classical
variable {A D X Z : Type} {J : Band}

def treeEdges : Edges Addr := fun d x y => y = d::x

theorem tree_serial : FullEdges treeEdges := fun _ _ => ⟨_,rfl⟩

theorem tree_endpoints (u x y : Addr) : endpoints treeEdges u x y ↔ y = u ++ x := by
  induction u generalizing y with
  | nil => simp [endpoints]
  | cons d u ih => simp [endpoints,treeEdges,ih]

theorem slot_resolution (t : Tree Addr) : Resolution (slotEdges treeEdges) [] t ↔ t = slot := by
  constructor
  · intro h
    funext u
    induction u with
    | nil => exact h.1
    | cons d u ih => simpa [ih,slot] using (tree_endpoints _ _ _).mp (h.2 u d)
  · rintro rfl
    exact ⟨rfl,fun _ _ => (tree_endpoints _ _ _).mpr rfl⟩

def pointAt (x : Addr) : Addr → Option Addr
  | [] => none
  | d::u => some (slot (d::u) ++ (true::x))

theorem point_step (x u : Addr) (d : Bool) (y : Option Addr) :
    sideEdges treeEdges x d (pointAt x u) y ↔ y = pointAt x (d::u) := by
  cases u <;> simp [pointAt,sideEdges,sideRoute,tree_endpoints,slot]

theorem point_path (x u : Addr) (y : Option Addr) :
    endpoints (sideEdges treeEdges x) u none y ↔ y = pointAt x u := by
  induction u generalizing y with
  | nil => rfl
  | cons d u ih => simp only [endpoints,ih,exists_eq_left,point_step]

theorem slot_injective : Function.Injective slot := by
  intro u v h
  induction u generalizing v with
  | nil => cases v <;> simp_all [slot]
  | cons d u ih =>
    cases v with
    | nil => simp [slot] at h
    | cons b v =>
      simp only [slot,List.cons.injEq,true_and] at h
      rw [h.1,ih h.2]

noncomputable def sideIso (x : Addr) : Addr ≃ SidePoint treeEdges x :=
  Equiv.ofBijective (fun u => ⟨pointAt x u,u,(point_path _ _ _).mpr rfl⟩) (by
    constructor
    · intro u v h
      have e : pointAt x u = pointAt x v :=
        congrArg (fun s : SidePoint treeEdges x => s.val) h
      cases u <;> cases v <;> simp only [pointAt,Option.some.injEq,List.append_cancel_right_eq] at e
      · rfl
      · contradiction
      · contradiction
      · exact slot_injective e
    · rintro ⟨y,u,h⟩
      exact ⟨u,Subtype.ext ((point_path _ _ _).mp h).symm⟩)

def changeCarrier (a : Z ≃ X) (B : SideTests Z A D) : SideTests X A D :=
  ⟨fun f => B.base (f ∘ a),fun i f => B.correct i (f ∘ a),B.letter⟩

theorem decode_carrier (a : Z ≃ X) (B : SideTests Z A D) (s : SignalsAt X A D) :
    graphDecode (changeCarrier a B) s = graphDecode B (s ∘ a) := by
  have e : exclusiveBits s ↔ exclusiveBits (s ∘ a) := by
    simp only [exclusiveBits,Function.comp_apply,a.surjective.forall]
  have b : readBase (changeCarrier a B) s ↔ readBase B (s ∘ a) := by
    constructor
    · exact fun ⟨x,r,h⟩ => ⟨x ∘ a,fun _ => r _,h⟩
    · rintro ⟨x,r,h⟩
      refine ⟨x ∘ a.symm,fun u => ?_,?_⟩
      · simpa using r (a.symm u)
      · simpa [changeCarrier,Function.comp_assoc] using h
  have c : readPair (changeCarrier a B) s ↔ readPair B (s ∘ a) := by
    constructor
    · intro h i
      obtain ⟨x,r,k⟩ := h i
      exact ⟨x ∘ a,fun _ => r _,k⟩
    · intro h i
      obtain ⟨x,r,k⟩ := h i
      refine ⟨x ∘ a.symm,fun u => ?_,?_⟩
      · simpa using r (a.symm u)
      · simpa [changeCarrier,Function.comp_assoc] using k
  have d (i) : differentAt (changeCarrier a B) s i ↔ differentAt B (s ∘ a) i := by
    simp only [differentAt,changeCarrier,Function.comp_apply,a.surjective.exists]
  simp only [graphDecode,e,b,c,d]

variable [Fintype A] [Fintype D]

theorem tree_signals (p : Tree Bool) (x : Addr) :
    serialBits (A := A) (D := D) Finset.univ.toList treeEdges (slot x) p ∘ sideIso (slot x) =
      tracks (querySide A D p x) := by
  funext u i
  change (∃ y, endpoints treeEdges (sideRoute (slot x) (pointAt (slot x) u)
    (probePath i Finset.univ.toList ++ [true])).2
    (sideRoute (slot x) (pointAt (slot x) u) (probePath i Finset.univ.toList ++ [true])).1 y ∧
    p y = true) = _
  cases u <;> cases i <;> simp [tree_endpoints,pointAt,slot,sideRoute,tracks,querySide,queryPath]

theorem serial_exposed_tree (U : Tree A → Prop) {V : Bool → Tree A → Prop}
    (C : Certificates A D V) (t : Tree (Letter J × Bool)) :
    serialExposed Finset.univ.toList treeEdges
      (fun x => changeCarrier (sideIso x) ⟨U,C.correct,C.letter⟩)
      (J := J) (Prod.fst ∘ t) (Prod.snd ∘ t) [] ↔ exposed U C t := by
  unfold serialExposed
  rw [total_functional (slot_edges_total tree_serial) _ _ _ ((slot_resolution _).mpr rfl)
    (fun s => (slot_resolution s).mp)]
  have eq : (fun x => graphDecode (changeCarrier (sideIso x) ⟨U,C.correct,C.letter⟩)
      (serialBits Finset.univ.toList treeEdges x (Prod.snd ∘ t))) ∘ slot =
      decode U C ∘ querySide A D (Prod.snd ∘ t) := by
    funext x
    simp only [Function.comp_apply,decode_carrier,tree_signals,graph_decode_tree]
  rw [eq]
  rfl

end Index
