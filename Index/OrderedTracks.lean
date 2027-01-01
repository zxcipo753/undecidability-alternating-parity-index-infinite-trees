module
public import Index.OrderedSigns
public import Index.ClockPairs
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

abbrev Ledger (K : Band) (W : Type) (L : Bool → Band) (S : Bool → Type) :=
  Tape (Annotated K W) L S
open SyntaxCode Effective
variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Ink K W) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated K W) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Page K W → Prop}

def trackOK (n : ℕ) (e : Edges X) (x : X) (i : Bool) (t : X → Ledger K W L S) :=
  common e x (Prod.fst ∘ t) (B i) (q i) (fun z => (t z).2 i) ∧
    checked e (fun z => (t z).1.2) (clockTest n)

def tracks (n : ℕ) (e : Edges X) (x : X) : SideTests (SidePoint e x) (Ink K W) (Ledger K W L S) where
  base := boxAt U r (reachableSide e x) (sideRoot e x)
  correct := trackOK B q n (reachableSide e x) (sideRoot e x)
  letter _ y := y.1.1

theorem track_sound (h : Witnesses B q V) (n : ℕ) (m : FullEdges e) (x : X)
    (i : Bool) (w : X → Ledger K W L S) (k : trackOK B q n e x i w) :
    guaranteed (V n) e x i (fun y => (w y).1.1) := by
  intro t z
  exact (h _ _ _).mpr ⟨(Prod.fst ∘ w) ∘ t,box_resolution (B := B i)
    (common_sound m x _ (B i) (q i) (fun _ => false) _ k.1) t z,
    check_resolution _ z _ k.2,rfl⟩

def timedCert (h : Witnesses B q V) (n : ℕ) :
    Certificates (Ink K W) (Ledger K W L S) (V n) where
  letter _ y := y.1.1
  correct i t := (treeCert B q).correct i t ∧ checked treeEdges (fun z => (t z).1.2) (clockTest n)
  sound i t k := (h _ _ _).mpr ⟨_,(treeCert B q).sound i t k.1,k.2,rfl⟩
  complete i t k := by
    obtain ⟨w,s,r,rfl⟩ := (h _ _ _).mp k
    obtain ⟨z,a,u⟩ := (treeCert B q).complete i w s
    subst w
    exact ⟨z,⟨a,r⟩,rfl⟩

theorem track_functional (h : Witnesses B q V) (n : ℕ) (x : Addr) :
    tracks U r B q n treeEdges x =
      changeCarrier (sideIso x) ⟨Accept U r,(timedCert B q h n).correct,(timedCert B q h n).letter⟩ := by
  have base : (tracks U r B q n treeEdges x).base =
      fun f => Accept U r (f ∘ sideIso x) :=
    funext fun f => propext (functional_mixed (sideIso x) (side_iso_edges x) f U r (fun _ => false))
  have cert : (tracks U r B q n treeEdges x).correct =
      fun i f => (timedCert B q h n).correct i (f ∘ sideIso x) :=
    funext fun i => funext fun f => propext (and_congr
      (functional_advice (sideIso x) (side_iso_edges x) (Prod.fst ∘ f) (B i) (q i) (fun y => (f y).2 i))
      (check_iso (sideIso x) (side_iso_edges x) (fun y => (f y).1.2) _))
  unfold changeCarrier tracks
  congr 1

end OrderedGraph
end Index
