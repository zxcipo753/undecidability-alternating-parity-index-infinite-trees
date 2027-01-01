module
public import Index.SerialFlags
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Mark
set_option maxHeartbeats 1000000
variable {J : Band} {X A Q D : Type} {e : Edges X}

def sideRoot (e : Edges X) (x : X) : SidePoint e x := ⟨none,[],rfl⟩

theorem reaches_side (e : Edges X) (x : X) (y : SidePoint e x) :
    ∃ u, endpoints (reachableSide e x) u (sideRoot e x) y := by
  obtain ⟨u,h⟩ := y.property
  refine ⟨u,?_⟩
  induction u generalizing y with
  | nil => exact Subtype.ext h
  | cons d u ih =>
    obtain ⟨z,r,g⟩ := h
    exact ⟨⟨z,u,r⟩,ih _ r,g⟩

theorem side_iso_edges (x : Addr) (d : Bool) (u : Addr) (y : SidePoint treeEdges x) :
    reachableSide treeEdges x d (sideIso x u) y ↔ y = sideIso x (d::u) := by
  change sideEdges treeEdges x d (pointAt x u) y.val ↔ _
  rw [point_step]
  exact ⟨fun v => Subtype.ext v,fun v => congrArg Subtype.val v⟩

variable {K : Bool → Band} {S : Bool → Type}
    (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (K i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (K i) (S i))

def sides (e : Edges X) (x : X) : SideTests (SidePoint e x) A (Tape A K S) where
  base l := Win (mixed (reachableSide e x) l U a) true (sideRoot e x,r)
  correct i t := common (reachableSide e x) (sideRoot e x) (Prod.fst ∘ t)
    (B i) (q i) (fun z => (t z).2 i)
  letter _ := Prod.fst

def forced (e : Edges X) (x : X) (i : Bool) (l : SidePoint e x → A) :=
  Win (mixed (reachableSide e x) l (B i) (b i)) true (sideRoot e x,q i)

theorem side_sound (m : FullEdges e) (x : X) (i : Bool) (t : SidePoint e x → Tape A K S)
    (h : (sides U r a B q e x).correct i t) :
    forced B q b e x i ((sides U r a B q e x).letter i ∘ t) :=
  common_sound (reachable_serial m x) _ _ _ _ _ _ h

theorem side_trace (x : X) (i : Bool) (t : SidePoint e x → Tape A K S)
    {c : Pair J true} (adj : color J c.high = color J c.low+1) :
    (sides U r a B q e x).correct i t ↔
      ((t (sideRoot e x)).2 i (q i)).1 ∧
      Win (choiceGame false (reachableSide e x) t
        (traceTest (B i) Prod.fst (fun z => z.2 i) c)) true (sideRoot e x,none) :=
  serial_trace_exact (B := B i) (q := q i) (t := t) (letter := Prod.fst)
    (row := fun z : Tape A K S => z.2 i) (reaches_side e x) adj

def treeCert : Certificates A (Tape A K S) (fun i => Accept (B i) (q i)) :=
  certify K B q (fun _ _ => Iff.rfl)

theorem sides_functional (x : Addr) :
    sides U r a B q treeEdges x =
      changeCarrier (sideIso x) ⟨Accept U r,(treeCert B q).correct,(treeCert B q).letter⟩ := by
  have base : (sides U r a B q treeEdges x).base =
      fun f => Accept U r (f ∘ sideIso x) :=
    funext fun f => propext (functional_mixed (sideIso x) (side_iso_edges x) f U r a)
  have cert : (sides U r a B q treeEdges x).correct =
      fun i f => (treeCert B q).correct i (f ∘ sideIso x) :=
    funext fun i => funext fun f => propext (functional_advice (sideIso x)
      (side_iso_edges x) (Prod.fst ∘ f) (B i) (q i) (fun y => (f y).2 i))
  unfold changeCarrier sides
  congr 1

theorem forced_functional (x : Addr) (i : Bool) (l : SidePoint treeEdges x → A) :
    forced B q b treeEdges x i l ↔ Accept (B i) (q i) (l ∘ sideIso x) :=
  functional_mixed (sideIso x) (side_iso_edges x) _ _ _ _

theorem functional_restriction [Fintype A] [Fintype (Tape A K S)] (t : Tree (Letter J × Bool)) :
    serialExposed Finset.univ.toList treeEdges (sides U r a B q treeEdges)
      (J := J) (Prod.fst ∘ t) (Prod.snd ∘ t) [] ↔ exposed (Accept U r) (treeCert B q) t := by
  rw [funext (sides_functional U r a B q)]
  exact serial_exposed_tree _ _ _

end SerialProof
end Index
