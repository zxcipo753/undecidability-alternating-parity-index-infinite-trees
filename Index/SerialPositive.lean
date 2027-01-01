module
public import Index.SideCircuit
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open Mark
variable {L : Bool → Band} {S T : Bool → Type}

theorem announced_iff (m : FullEdges e) (l : X → Notice J) (v : X → Value) (x : X)
    (ok : ∀ y, Consistent (v y) (l y)) {d : Pair J false} {c : Pair J true}
    (a : color J d.high = color J d.low+1) (b : color J c.high = color J c.low+1) :
    announced e l x d c ↔ SerialTotal e x (Prod.fst ∘ l) v := by
  simp only [announced,above,peakAt,SerialTotal,Function.comp_apply,(ok _).1,(ok _).2.1]
  apply and_congr_right
  intro bot
  by_cases z : ∃ t, Resolution e x t ∧ ∃ u, (l (t u)).1.1 = false ∧ v (t u) = .top
  · exact iff_of_true (Or.inl z) (Or.inl z)
  apply or_congr Iff.rfl
  apply reachable_forecast m _ _ _ _ _ a b
  intro t r u g
  apply (ok (t u)).2.2
  have p := bot t r u g
  have q : v (t u) ≠ .top := fun w => z ⟨t,r,u,g,w⟩
  cases w : v (t u) with
  | bottom => exact (p w).elim
  | top => exact (q w).elim
  | letter => simp [ordinary,Function.comp_def,w]

theorem circuit_formula (width : 3 ≤ J.width) :
    ∃ p : Mu J Bool (Notice J) Empty, Ready Empty.elim rises p ∧
      ∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge →
        ∀ (H : Feed J J Bool) (v : X → Value), (∀ y, Consistent (v y) ((sampleAt M H).label y)) →
          ∀ x, interp M (insertQueries H p) Empty.elim x ↔
            SerialTotal (slotEdges M.edge) x (Prod.fst ∘ M.label) v := by
  obtain ⟨d,h⟩ := adjacent_pair width false
  obtain ⟨c,k⟩ := adjacent_pair width true
  obtain ⟨p,n,t⟩ := skeleton_formula d c
  refine ⟨p,n,fun X M m H v ok x => ?_⟩
  rw [insert_eval H p n.2]
  exact (t X (sampleAt M H) (slot_edges_total m) x).trans (announced_iff (slot_edges_total m) _ v x ok h k)

variable (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (L i) (S i))
    (Y : ∀ i, Test J A (T i)) (u : ∀ i, T i) (v : ∀ i, Mode J (T i))

noncomputable def onGraph (o : List (Bit A (Tape A L S)))
    (M : LampFrame (Letter (up J)) X) (x : X) :=
  serialExposed o M.edge (sides U r a B q M.edge) (Prod.fst ∘ M.label) (Prod.snd ∘ M.label) x

theorem serial_positive [Fintype A] [Fintype Q] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    (width : 3 ≤ J.width) (o : List (Bit A (Tape A L S))) (h : OnAll U r a B q b Y u v) :
    ∃ p : Probe J (Letter (up J)), Green p ∧
      ∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
        interp M p Empty.elim x ↔ onGraph U r a B q o M x := by
  obtain ⟨H,n,f⟩ := construct_queries U r a B q b Y u v width o h
  obtain ⟨p,k,w⟩ := circuit_formula width
  exact ⟨insertQueries H p,insert_ready H n p Empty.elim k.1,
    fun X M m => w X M m H _ (f X M m)⟩

theorem positive_one_relation [Fintype A] [Fintype Q] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    (width : 3 ≤ J.width) (o : List (Bit A (Tape A L S))) (h : OnAll U r a B q b Y u v)
    (E : Alphabet (Letter (up J))) :
    ∃ p : Mu J Unit Bool Empty, Ready Empty.elim (· ≤ ·) p ∧
      (∀ t : Tree (Letter (up J) × Bool),
        interp (encodeFrame E (treeSystem t) false) p Empty.elim (original E []) ↔
        onGraph U r a B q o (treeSystem t).frame []) ∧
      ∀ {K : Band} (z : Probe K (Letter (up J))),
        (∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
          interp M z Empty.elim x ↔ onGraph U r a B q o M x) →
        ∀ (X : Type) (M : Frame Unit Bool X) x,
          interp M p Empty.elim x ↔ interp M (unlabel E z) Empty.elim x := by
  obtain ⟨p,n,w⟩ := serial_positive U r a B q b Y u v width o h
  exact ⟨unlabel E p,⟨(unlabel_ranked E p).mpr n.1,unlabel_positive _ E p n.2⟩,
    fun t => (binary_roundtrip E (treeSystem t) false p []).trans
      (w _ _ tree_serial []),
    fun {_} z eq _ => unlabel_equiv E p z (fun X M m x => (w X M m x).trans (eq X M m x).symm)⟩

end SerialProof
end Index
