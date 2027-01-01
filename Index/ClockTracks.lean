module
public import Index.UniversalBox
public import Index.ClockNumbers
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open SyntaxCode Effective
variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Letter J) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated J) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Board J → Prop}

def Witnesses (V : ℕ → Bool → Board J → Prop) :=
  ∀ n i (t : Board J), V n i t ↔
    ∃ w : Tree (Annotated J), Accept (B i) (q i) w ∧
      checked treeEdges (Prod.snd ∘ w) (clockTest n) ∧ Prod.fst ∘ w = t

theorem witnesses_exist {G : Type} [Listable Q] [Listable G] [Inhabited G]
    (J : Band) (M : MachineRule Q (Sheet G)) (a b c : G) :
    ∃ (L : Bool → Band) (S : Bool → Type) (_ : ∀ i, Fintype (S i))
      (B : ∀ i, Test (L i) (Annotated J) (S i)) (q : ∀ i, S i),
        Witnesses B q (inputSign M a b c J) := by
  have all := panel_regular M a b c J
  unfold Regular Recognizes at all
  choose L S f B q h using all
  refine ⟨L,S,f,B,q,fun n i t => ?_⟩
  constructor
  · intro z
    obtain ⟨k,g⟩ := claim_ok M a b c n t
    exact ⟨fun u => (t u,claimAt M a b c n t u),
      (h _ _).mpr ⟨k,(panel_truth M a b c t n i).mp z⟩,g,rfl⟩
  · rintro ⟨w,v,k,rfl⟩
    exact panel_sound M a b c _ _ _ ((h _ _).mp v) k

def trackOK (n : ℕ) (e : Edges X) (x : X) (i : Bool) (t : X → Ledger J L S) :=
  common e x (Prod.fst ∘ t) (B i) (q i) (fun z => (t z).2 i) ∧
    checked e (fun z => (t z).1.2) (clockTest n)

def tracks (n : ℕ) (e : Edges X) (x : X) : SideTests (SidePoint e x) (Letter J) (Ledger J L S) where
  base := boxAt U r (reachableSide e x) (sideRoot e x)
  correct := trackOK B q n (reachableSide e x) (sideRoot e x)
  letter _ y := y.1.1

theorem track_sound (h : Witnesses B q V) (n : ℕ) (m : FullEdges e) (x : X)
    (i : Bool) (w : X → Ledger J L S) (k : trackOK B q n e x i w) :
    guaranteed (V n) e x i (fun y => (w y).1.1) := by
  intro t z
  exact (h _ _ _).mpr ⟨(Prod.fst ∘ w) ∘ t,box_resolution (B := B i)
    (common_sound m x _ (B i) (q i) (fun _ => false) _ k.1) t z,
    check_resolution _ z _ k.2,rfl⟩

def timedCert (h : Witnesses B q V) (n : ℕ) :
    Certificates (Letter J) (Ledger J L S) (V n) where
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

variable [∀ i, Fintype (S i)]

noncomputable def liveGame (n : ℕ) (M : LampFrame (Letter (up J)) X) (x : X) :=
  serialExposed Finset.univ.toList M.edge (tracks U r B q n M.edge)
    (Prod.fst ∘ M.label) (Prod.snd ∘ M.label) x

theorem live_tree (h : Witnesses B q V) (n : ℕ) (t : Tree (Letter (up J) × Bool)) :
    liveGame U r B q n (treeSystem t).frame [] ↔
    exposed (J := J) (Accept U r) (timedCert B q h n) t := by
  change serialExposed _ treeEdges (tracks U r B q n treeEdges) _ _ [] ↔ _
  rw [funext (track_functional U r B q h n)]
  exact serial_exposed_tree _ _ _

theorem live_order (n : ℕ)
    (M N : LampFrame (Letter (up J)) X) (m : FullEdges M.edge) (e : M.edge = N.edge)
    (k : ∀ x, varyBit (· ≤ ·) (M.label x) (N.label x)) (x : X) :
    liveGame U r B q n M x → liveGame U r B q n N x := by
  have same : Prod.fst ∘ M.label = Prod.fst ∘ N.label := funext fun z => (k z).1
  unfold liveGame
  rw [← e,← same]
  exact serial_exposed_increases m _ _ _ (fun z => (k z).2) x

end SerialProof
end Index
