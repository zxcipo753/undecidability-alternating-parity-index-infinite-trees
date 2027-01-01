module
public import Index.SerialSideTests
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Mark
set_option maxHeartbeats 1000000
variable {J : Band} {X A Q D : Type} {e : Edges X}

def playTests (e : Edges X) (x : X) (g : X → Letter (up J)) (r : X → Flags)
    (a : Pair J false) (c : Pair J true) :=
  Win (choiceGame false e (fun y => (g y,r y)) (guardTest c)) true (x,none) ∧
  Win (choiceGame true e (fun y => (g y,r y)) (forecast a)) true (x,none)

theorem reachable_forecast (m : FullEdges e) (x : X)
    (g : X → Letter (up J)) (f : X → Mark) (r : X → Flags)
    (v : ∀ t, Resolution e x t → Valid (g ∘ t) (f ∘ t) (r ∘ t))
    {a : Pair J false} {c : Pair J true}
    (adj : color J a.high = color J a.low+1) (co : color J c.high = color J c.low+1) :
    playTests e x g r a c ↔ SerialWin e x g f := by
  rw [playTests,all_choices m (linear_challenge c),choices_exact m (linear_forecast a),
    serial_win_exact m]
  constructor
  · rintro ⟨h,t,b,w⟩
    have all := fun u l => (path_test co (v u l)).mp (h u l)
    exact ⟨all,t,b,forecast_extract adj (v t b) (all t b) w⟩
  · rintro ⟨h,t,b,w⟩
    exact ⟨fun u l => (path_test co (v u l)).mpr (h u l),t,b,
      forecast_build adj (v t b) w⟩

variable {K : Bool → Band} {S : Bool → Type}
    (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (K i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (K i) (S i))

def aboveBottom (T : SideTests X A D) (s : SignalsAt X A D) :=
  ¬ exclusiveBits s ∨ readBase T s ∨ readPair T s

def atTop (T : SideTests X A D) (s : SignalsAt X A D) :=
  ¬ exclusiveBits s ∨
    (readBase T s ∧ readPair T s ∧ differentAt T s false ∧ differentAt T s true)

theorem serial_transfer (m : FullEdges e) (x : X)
    (Y : ∀ y, Bool → (SidePoint e y → A) → Prop)
    (cover : ∀ y, Covers (sides U r a B q e y).base (forced B q b e y) (Y y))
    (g : X → Letter (up J)) (s : ∀ y, SignalsAt (SidePoint e y) A (Tape A K S))
    {l : Pair J false} {c : Pair J true}
    (adj : color J l.high = color J l.low+1) (co : color J c.high = color J c.low+1) :
    let T := sides U r a B q e
    SerialTotal (slotEdges e) x g (fun y => graphDecode (T y) (s y)) ↔
      (∀ t, Resolution (slotEdges e) x t → ∀ u, (g (t u)).1 = false →
        aboveBottom (T (t u)) (s (t u))) ∧
      ((∃ t, Resolution (slotEdges e) x t ∧ ∃ u, (g (t u)).1 = false ∧
        atTop (T (t u)) (s (t u))) ∨
      playTests (slotEdges e) x g (fun y => graphFlags (T y) (Y y) (s y)) l c) := by
  intro T
  let v := fun y => graphDecode (T y) (s y)
  have bottom (y) : aboveBottom (T y) (s y) ↔ v y ≠ .bottom :=
    (graph_exceptions _ _).1.symm
  have top (y) : atTop (T y) (s y) ↔ v y = .top :=
    (graph_exceptions _ _).2.symm
  simp only [SerialTotal,bottom,top]
  apply and_congr_right
  intro ok
  by_cases hit : ∃ t, Resolution (slotEdges e) x t ∧ ∃ u, (g (t u)).1 = false ∧ v (t u) = .top
  · exact iff_of_true (Or.inl hit) (Or.inl hit)
  apply or_congr Iff.rfl
  symm
  apply reachable_forecast (slot_edges_total m) _ _ _ _ _ adj co
  intro t u z h
  have nt : v (t z) ≠ .top := fun d => hit ⟨t,u,z,h,d⟩
  have nb : v (t z) ≠ .bottom := ok t u z h
  have ordinary_eq : ∀ w : Value, w ≠ .bottom → w ≠ .top → w = .letter (ordinary w) := by
    rintro (_|_|_) <;> simp [ordinary]
  exact graph_table (T (t z)) (cover _) (side_sound U r a B q b m _)
    _ _ (ordinary_eq _ nb nt)

-- All the queries used in the forecast and in the two exception tests
-- persist under independent increases of the bits, even at collisions.
theorem positive_queries (T : SideTests X A D) (Y : Bool → (X → A) → Prop)
    {s t : SignalsAt X A D} (inc : ∀ y i, s y i → t y i) :
    (aboveBottom T s → aboveBottom T t) ∧ (atTop T s → atTop T t) ∧
    More (graphFlags T Y s) (graphFlags T Y t) := by
  have ord := graph_decode_order T inc
  have base : readBase T s → readBase T t :=
    fun ⟨x,v,h⟩ => ⟨x,fun z => inc _ _ (v z),h⟩
  have both : readPair T s → readPair T t := by
    intro c i
    obtain ⟨w,p,r⟩ := c i
    exact ⟨w,fun z => inc _ _ (p z),r⟩
  refine ⟨fun v => (graph_exceptions T t).1.mp (ord.1 ((graph_exceptions T s).1.mpr v)),
    fun v => (graph_exceptions T t).2.mp (ord.2.1 ((graph_exceptions T s).2.mpr v)),
    both,?_,?_⟩
  · rintro i ⟨h,v,z,r,d,u,w,n⟩
    exact ⟨base h,both v,z,r,d,inc _ _ u,inc _ _ w,n⟩
  · rintro i ⟨h,y,v,w⟩
    exact ⟨base h,y,fun z => inc _ _ (v z),w⟩

end SerialProof
end Index
