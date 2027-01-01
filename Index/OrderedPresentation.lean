module
public import Index.OrderedCircuit
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

theorem room_palette (lt : J.width < G.width) : Nonempty (Palette J G) := by
  let l := List.finRange J.width
  have ord : l.Pairwise (· < ·) := List.pairwise_lt_finRange _
  obtain ⟨f,u⟩ : ∃ f : Color J → Color G, Renames l f := by
    rcases start_parity J l G.lo with v|v
    · exact fit_rename l ord _ v le_rfl (by simp [l]; omega)
    · exact fit_rename l ord _ v (by omega) (by simp [l]; omega)
  exact ⟨⟨f,fun a b k => Nat.le_of_add_le_add_left
    (u.2 a (by simp [l]) b (by simp [l]) (Nat.add_le_add_left k _)),fun a => u.1 a (by simp [l])⟩⟩

theorem color_ready {R : A → A → Prop} (s : Palette J G) {t : Mu J Bool A Empty}
    (k : SerialProof.Ready Empty.elim R t) : SerialProof.Ready Empty.elim R (reband s t) := by
  refine ⟨reband_rank s _ k.1,?_⟩
  suffices ∀ {V : Type} (p : Mu J Bool A V), p.positive R →
      (paint s Mu.atom p).positive R from this _ k.2
  intro V p
  induction p with
  | atom => exact id
  | var => exact id
  | conj _ _ i j | disj _ _ i j => exact fun h => ⟨i h.1,j h.2⟩
  | dia _ _ i | box _ _ i | bind _ _ i => exact i
open SyntaxCode Effective

variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Ink K W) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated K W) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Page K W → Prop}


variable (o : List (Cost.Port K W (Ledger K W L S)))
variable [Fintype W] [Fintype Q] [∀ i, Fintype (S i)] (al : Listing (Letter (up K) × Bool))

def Represents (n : ℕ) (t : Probe G (Letter (up K))) :=
  ∀ (X : Type) (M : LampFrame (Letter (up K)) X), FullEdges M.edge → ∀ x,
    interp M t Empty.elim x ↔ gameAt U r B q n M x

theorem presentation (high : 3 ≤ K.width) (width : 3 ≤ J.width) (ord : OrderedTest below U)
    (h : Witnesses B q V) (nm : ∀ n, NoMeet (Accept U r) (V n)) :
    ∃ t : ℕ → Probe J (Letter (up K)), Numbered al t ∧ ∀ n,
      (t n).ranked Empty.elim ∧ Represents U r B q n (t n) := by
  obtain ⟨H,c,k,f⟩ := numbered_queries U r B q Finset.univ.toList al width ord h nm
  obtain ⟨p,g,w⟩ := outside (low_fit width high)
  exact ⟨fun n => insertQueries (H n) p,insert_comp al H c p Empty.elim,fun n =>
    ⟨(insert_ready (H n) (R := Eq) (fun i => ⟨k n i,positive_eq _⟩) p Empty.elim g.1).1,
    fun X M m => w X M m (H n) _ (f n X M m)⟩⟩

include al in
theorem covered (high : 3 ≤ K.width) (width : 3 ≤ J.width) (ord : OrderedTest below U)
    (h : Witnesses B q V) (nm : ∀ n, NoMeet (Accept U r) (V n))
    (n : ℕ) (c : boxFamily U r (V n)) :
    ∃ t : Probe J (Letter (up K)), Green t ∧ Represents U r B q n t := by
  obtain ⟨H,k,f⟩ := positive_queries U r B q Finset.univ.toList al width ord h nm n c
  obtain ⟨p,g,w⟩ := outside (low_fit width high)
  exact ⟨_,insert_ready H k p Empty.elim g.1,fun X M m => w X M m H _ (f X M m)⟩

include al in
theorem upper (lt : J.width < G.width) (s : K = up G) (width : 3 ≤ J.width) (ord : OrderedTest below U)
    (h : Witnesses B q V) (nm : ∀ n, NoMeet (Accept U r) (V n)) (n : ℕ) :
    ∃ t : Probe G (Letter (up K)), Green t ∧ Represents U r B q n t := by
  subst K
  obtain ⟨H,k,f⟩ := raw_queries U r B q Finset.univ.toList al width ord h nm n
  obtain ⟨a⟩ := room_palette lt
  obtain ⟨p,g,w⟩ := outside (high_fit (show 3 ≤ G.width by omega))
  let F := fun i => reband a (H i)
  refine ⟨_,insert_ready F (fun i => color_ready a (k i)) p Empty.elim g.1,
    fun X M m => w X M m F _ ?_⟩
  have eq : sampleAt M F = sampleAt M H := by
    simp only [sampleAt,F,reband_eval]
  rw [eq]
  exact f X M m

end OrderedGraph
end Index
