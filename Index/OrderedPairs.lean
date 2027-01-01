module
public import Index.OrderedAdvice
public import Index.OrderedTracks
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
open SyntaxCode Effective
variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Ink K W) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated K W) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Page K W → Prop}

variable [Fintype W] [∀ i, Fintype (S i)] (al : Listing (Z × Bool))
  (o : List (Bit (Base K W) (Ledger K W L S)))

theorem row_query (width : 3 ≤ G.width) (i : Bool) :
    ∃ t : ℕ → Probe G Z, Numbered al t ∧ (∀ n, Green (t n)) ∧
      ∀ n (X : Type) (M : LampFrame Z X) (x : X), FullEdges M.edge →
        clearRows (SerialProof.lit o M x) →
        (interp M (t n) Empty.elim x ↔
          ∃ w, (∀ y, SerialProof.lit o M x y (.inr (i,w y))) ∧ (tracks U r B q n M.edge x).correct i w) := by
  obtain ⟨c,d⟩ := adjacent_pair width true
  let p := fun w : Ledger K W L S => w.1.2
  obtain ⟨a,k,g⟩ := separate_query Z o (B i) (q i) Prod.fst
    (fun w : Ledger K W L S => w.2 i) i d
  let s := fun n b => inspectCheck (J := G) (Z := Z) o p i (clockTest n) b
  refine ⟨fun n => .conj a (insist (s n)),num_and (Computable.const _)
    (num_insist (clock_number G al o p i)),fun n => green_and k
      (insist_ready (fun b => inspect_ready o p i _ b)),?_⟩
  intro n X M x m e
  have same (t : SidePoint M.edge x → Ledger K W L S) (h : ∀ y, SerialProof.lit o M x y (.inr (i,t y))) :
      interp M (insist (s n)) Empty.elim x ↔
      checked (reachableSide M.edge x) (p ∘ t) (clockTest n) :=
    (insist_exact _ _ _).trans (forall_congr' (fun y => inspect_exact o p i M x e t h _ y))
  change (interp M a Empty.elim x ∧ interp M (insist (s n)) Empty.elim x) ↔ _
  rw [g X M x m e]
  exact ⟨fun ⟨⟨t,h,w⟩,v⟩ => ⟨t,h,w,(same t h).mp v⟩,
    fun ⟨t,h,w,v⟩ => ⟨⟨t,h,w⟩,(same t h).mpr v⟩⟩

theorem rows_query (width : 3 ≤ G.width) :
    ∃ t : ℕ → Probe G Z, Numbered al t ∧ (∀ n, Green (t n)) ∧
      ∀ n (X : Type) (M : LampFrame Z X) (x : X), FullEdges M.edge →
        clearRows (SerialProof.lit o M x) →
        (interp M (t n) Empty.elim x ↔
          ∀ i, ∃ w, (∀ y, SerialProof.lit o M x y (.inr (i,w y))) ∧ (tracks U r B q n M.edge x).correct i w) := by
  obtain ⟨a,u,k,g⟩ := row_query U r B q al o width false
  obtain ⟨b,v,j,h⟩ := row_query U r B q al o width true
  refine ⟨fun n => .conj (a n) (b n),num_and u v,fun n => green_and (k n) (j n),?_⟩
  intro n X M x m e
  exact (and_congr (g n X M x m e) (h n X M x m e)).trans
    ⟨fun w i => by cases i; exact w.1; exact w.2,fun w => ⟨w false,w true⟩⟩

end OrderedGraph
end Index
