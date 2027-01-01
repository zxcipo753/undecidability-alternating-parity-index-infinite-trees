module
public import Index.SerialOrdinary
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open Effective
variable {L : Bool → Band} {S : Bool → Type}

theorem serial_lower [Fintype A] [Fintype Z]
    {U : Tree A → Prop} {V : Bool → Tree A → Prop} (C : Certificates A Z V)
    (test : Recognizes J U) (sub : ∀ i t, V i t → U t) (dis : ∀ t, V false t → ¬ V true t)
    (E : Alphabet (Letter (up J))) (p : Mu J Unit Bool Empty) (n : p.ranked Empty.elim)
    (t : ∀ s, frameTrace E false p s ↔ exposed (J := J) U C s)
    {fin : Bool} {w : Mu J Unit Bool Empty} (k : Ready Empty.elim (· ≤ ·) w)
    (h : FrameEquivalent false fin w p) : Feasible J U V := by
  have g := (decides_equivalence listBool k.1 n false false).mp
    ((decides_equivalence listBool k.1 n false fin).mpr h)
  obtain ⟨D,f,B,q,m,v⟩ := frame_pull_order E false _ w k.1 k.2
  have pos : PositiveBitLanguage J (exposed (J := J) U C) :=
    ⟨D,f,B,q,fun r a => m r (a,false) (a,true) ⟨rfl,show false ≤ true by decide⟩,
      fun s => (v s).trans ((g _ (encodeFrame E (treeSystem s) false) (by simp [InClass])
        (original E [])).trans (t s))⟩
  exact extract_cover C sub dis test (iff_language (substitute_positive pos (game_test J))
    (visible_answer C))

variable (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (L i) (S i))

def HasSerialCover :=
  ∃ (T : Bool → Type) (_ : ∀ i, Fintype (T i)) (Y : ∀ i, Test J A (T i))
    (u : ∀ i, T i) (v : ∀ i, Mode J (T i)), OnAll U r a B q b Y u v

theorem tree_apart (h : Apart B q b) :
    ∀ t, Accept (B false) (q false) t → ¬ Accept (B true) (q true) t := by
  intro t
  have eq (i) : Win (mixed treeEdges t (B i) (b i)) true ([],q i) ↔
      Accept (B i) (q i) t :=
    functional_mixed (Equiv.refl _) (fun _ _ _ => Iff.rfl) t (B i) (q i) (b i)
  exact fun f g => h _ treeEdges tree_serial [] t ((eq false).mpr f) ((eq true).mpr g)

theorem graph_monotone (o : List (Bit A (Tape A L S)))
    (M N : LampFrame (Letter (up J)) X) (m : FullEdges M.edge) (e : M.edge = N.edge)
    (k : ∀ x, varyBit (· ≤ ·) (M.label x) (N.label x)) (x : X) :
    onGraph U r a B q o M x → onGraph U r a B q o N x := by
  have same : Prod.fst ∘ M.label = Prod.fst ∘ N.label := funext fun z => (k z).1
  unfold onGraph
  rw [← e,← same]
  exact serial_exposed_increases m o _ _ (fun z => (k z).2) x

theorem one_letter_bridge [Fintype A] [Fintype Q] [∀ i, Fintype (S i)]
    (width : 3 ≤ J.width) (h : Apart B q b)
    (sub : ∀ i t, Accept (B i) (q i) t → Accept U r t) (E : Alphabet (Letter (up J))) :
    ∃ p : Mu J Unit Bool Empty, p.ranked Empty.elim ∧
      (∀ t, frameTrace E false p t ↔ exposed (J := J) (Accept U r) (treeCert B q) t) ∧
      ∀ fin, FrameIncreasing false fin p ∧
      (HasSerialCover U r a B q b → ∃ w : Mu J Unit Bool Empty,
        Ready Empty.elim (· ≤ ·) w ∧ FrameEquivalent false fin w p) ∧
      ((∃ w : Mu J Unit Bool Empty, Ready Empty.elim (· ≤ ·) w ∧ FrameEquivalent false fin w p) →
        Feasible J (Accept U r) (fun i => Accept (B i) (q i))) := by
  let o := (Finset.univ : Finset (Bit A (Tape A L S))).toList
  obtain ⟨p,n,w⟩ := serial_ordinary U r a B q b width o h
  have rank := (unlabel_ranked E p).mpr n
  have eq : ∀ t, frameTrace E false (unlabel E p) t ↔ exposed (J := J) (Accept U r) (treeCert B q) t :=
    fun t => (binary_roundtrip E (treeSystem t) false p []).trans
      ((w _ _ tree_serial []).trans (functional_restriction U r a B q t))
  refine ⟨unlabel E p,rank,eq,fun fin => ⟨?_,?_,?_⟩⟩
  · intro X M N _ e k x
    apply unlabel_increases E p _ M N e k x
    intro Y D F m g j z l
    have mf : FullEdges F.edge := g ▸ (show FullEdges D.edge from m)
    exact (w Y F mf z).mpr (graph_monotone U r a B q o D F m g j z ((w Y D m z).mp l))
  · rintro ⟨T,f,Y,u,v,c⟩
    obtain ⟨z,k,_,a'⟩ := positive_one_relation U r a B q b Y u v width o c E
    exact ⟨z,k,fun X M _ => a' p w X M⟩
  · rintro ⟨z,k,v⟩
    exact serial_lower (treeCert B q) ⟨_,inferInstance,U,r,fun _ => Iff.rfl⟩ sub
      (tree_apart B q b h) E _ rank eq k v

end SerialProof
end Index
