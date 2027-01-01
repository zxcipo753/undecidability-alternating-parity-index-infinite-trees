module
public import Index.SerialDecode
@[expose] public section
namespace Index
variable {X A D : Type} {J : Band} {e : Edges X}

-- Paths have the same orientation as tree addresses.
def endpoints (e : Edges X) : Addr → X → X → Prop
  | [],x,y => y = x
  | d::u,x,y => ∃ z, endpoints e u x z ∧ e d z y

theorem endpoints_total (m : FullEdges e) (u : Addr) (x : X) : ∃ y, endpoints e u x y := by
  induction u with
  | nil => exact ⟨x,rfl⟩
  | cons d u ih =>
    obtain ⟨z,p⟩ := ih
    obtain ⟨y,r⟩ := m z d
    exact ⟨y,z,p,r⟩

def slotEdges (e : Edges X) : Edges X := fun d => endpoints e [d,false]
theorem slot_edges_total (m : FullEdges e) : FullEdges (slotEdges e) :=
  fun _ _ => endpoints_total m _ _

-- none denotes a fresh root, with the side header traversed only here.
def sideRoute (x : X) (z : Option X) (u : Addr) : X × Addr :=
  match z with
  | none => (x,u ++ [true])
  | some y => (y,u)

def sideEdges (e : Edges X) (x : X) : Edges (Option X) := fun d z y =>
  let r := sideRoute x z [d,false]
  ∃ t, y = some t ∧ endpoints e r.2 r.1 t

abbrev SidePoint (e : Edges X) (x : X) :=
  {z // ∃ u, endpoints (sideEdges e x) u none z}

def reachableSide (e : Edges X) (x : X) : Edges (SidePoint e x) :=
  fun d z y => sideEdges e x d z.1 y.1

theorem reachable_serial (m : FullEdges e) (x : X) : FullEdges (reachableSide e x) := by
  rintro ⟨z,u,h⟩ d
  let r := sideRoute x z [d,false]
  obtain ⟨y,a⟩ := endpoints_total m r.2 r.1
  have step : sideEdges e x d z (some y) := ⟨y,rfl,a⟩
  exact ⟨⟨some y,d::u,z,h,step⟩,step⟩

noncomputable def serialBits (o : List (Bit A D)) (e : Edges X) (x : X) (p : X → Bool) :
    SignalsAt (SidePoint e x) A D := fun z i =>
  let r := sideRoute x z.val (probePath i o ++ [true])
  ∃ y, endpoints e r.2 r.1 y ∧ p y = true

noncomputable def serialExposed (o : List (Bit A D)) (e : Edges X)
    (B : ∀ x, SideTests (SidePoint e x) A D)
    (g : X → Letter (up J)) (p : X → Bool) (x : X) :=
  SerialTotal (slotEdges e) x g (fun y => graphDecode (B y) (serialBits o e y p))

theorem serial_exposed_increases (m : FullEdges e) (o : List (Bit A D))
    (B : ∀ x, SideTests (SidePoint e x) A D) (g : X → Letter (up J))
    {p q : X → Bool} (le : ∀ y, p y ≤ q y) (x : X) :
    serialExposed o e B g p x → serialExposed o e B g q x := by
  apply total_order (slot_edges_total m)
  intro y
  apply graph_decode_order
  rintro z i ⟨r,h,a⟩
  exact ⟨r,h,le_antisymm le_top (a ▸ le r)⟩

-- Disjunction over one chosen bit from each endpoint.
def bitJoin (s : X → Bool → Prop) (i : Bool) :=
  if i then ∃ x, s x true else ∀ x, s x false

theorem bit_join_exact (s : X → Bool → Prop) (ne : ∀ x, ∃ i, s x i) (i : Bool) :
    bitJoin s i ↔ ∃ f : X → Bool, (∀ x, s x (f x)) ∧ (i = true ↔ ∃ x, f x = true) := by
  classical
  cases i
  · constructor
    · intro h; exact ⟨fun _ => false,h,by simp⟩
    · rintro ⟨f,r,h⟩ x
      have e : f x = false := Bool.eq_false_iff.mpr (fun t => Bool.false_ne_true (h.mpr ⟨x,t⟩))
      exact e ▸ r x
  · constructor
    · rintro ⟨x,h⟩
      choose f ok using ne
      refine ⟨Function.update f x true,?_,iff_of_true rfl ⟨x,by simp⟩⟩
      intro y
      by_cases e : y = x
      · simpa [e] using h
      · simpa [e] using ok y
    · rintro ⟨f,r,h⟩
      obtain ⟨x,a⟩ := h.mp rfl
      exact ⟨x,a ▸ r x⟩

theorem bit_join_preserves (s : X → Bool → Prop) (ne : ∀ x, ∃ i, s x i) :
    (∃ i, bitJoin s i) ∧ ((∀ x a b, s x a → s x b → a = b) →
      ∀ a b, bitJoin s a → bitJoin s b → a = b) := by
  classical
  constructor
  · have existsBit := ne
    choose f r using existsBit
    exact ⟨decide (∃ x, f x = true),(bit_join_exact s ne _).mpr ⟨f,r,decide_eq_true_iff⟩⟩
  · intro un a b ha hb
    obtain ⟨f,r,e⟩ := (bit_join_exact s ne a).mp ha
    obtain ⟨g,t,h⟩ := (bit_join_exact s ne b).mp hb
    rw [show f = g from funext (fun x => un x _ _ (r x) (t x))] at e
    exact Bool.eq_iff_iff.mpr (e.trans h.symm)

end Index
