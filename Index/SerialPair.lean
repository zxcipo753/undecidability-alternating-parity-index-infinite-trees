module
public import Index.SerialTag
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (L i) (S i))

noncomputable def combined [Fintype A] [∀ i, Fintype (S i)]
    (M : Frame Bool (Bare J) X) (x : X) :=
  attachGame M x (onGraph U r a B q Finset.univ.toList (light M))

theorem marked_upper [Fintype A] [Fintype Q] [∀ i, Fintype (S i)]
    (width : 3 ≤ J.width) (h : Apart B q b) (s : Palette J K) (d : Palette (up J) K) :
    ∃ p : Ground J K, p.ranked Empty.elim ∧
      (∀ (X : Type) (M : Frame Bool (Bare J) X), FullEdges M.edge → ∀ x,
        interp M p Empty.elim x ↔ combined U r a B q M x) ∧
      ∀ t, interp (plain t).frame p Empty.elim [] ↔
        tagged (J := J) (total (J := J) (decoder (Accept U r) (treeCert B q))) t := by
  obtain ⟨t,n,w⟩ := serial_ordinary U r a B q b width Finset.univ.toList h
  obtain ⟨p,g,z⟩ := two_sided s d t n
  obtain ⟨m,k,j⟩ := marker_formula J
  have mm {X : Type} (M : Frame Bool (Bare J) X) (y) :
      interp M (reband s m) Empty.elim y ↔ beacon M y = true := by
    rw [reband_eval]; exact j X M y
  have eq (X : Type) (M : Frame Bool (Bare J) X) (e : FullEdges M.edge) (x : X) :
      interp M p Empty.elim x ↔ onGraph U r a B q Finset.univ.toList (light M) x := by
    rw [z]; exact w X _ e x
  refine ⟨combine (reband s m) p,combine_rank (reband_rank s m k) g,
    fun X M e => combine_meaning M (mm M) _ (eq X M e),tag_plain (fun _ => mm _) _ ?_⟩
  intro f
  have fe : light (plain f).frame = (treeSystem (visible (W (J := J)) f)).frame := by
    have le : (light (plain f).frame).label = visible (W (J := J)) f :=
      funext fun u => Prod.ext rfl (beacon_tree f u)
    exact congrArg (fun l => (⟨l,treeEdges⟩ : LampFrame (Letter (up J)) Addr)) le
  rw [eq _ _ tree_serial,fe]
  exact (functional_restriction U r a B q _).trans (visible_answer (treeCert B q) f)

theorem marked_low [Fintype A] [Fintype Q] [∀ i, Fintype (S i)]
    (width : 3 ≤ J.width) (h : HasSerialCover U r a B q b) :
    ∃ p : Ground J J, p.ranked Empty.elim ∧
      ∀ (X : Type) (M : Frame Bool (Bare J) X), FullEdges M.edge → ∀ x,
        interp M p Empty.elim x ↔ combined U r a B q M x := by
  obtain ⟨T,f,Y,u,v,c⟩ := h
  obtain ⟨t,n,w⟩ := serial_positive U r a B q b Y u v width Finset.univ.toList c
  obtain ⟨m,k,j⟩ := marker_formula J
  refine ⟨combine m (lights (same J) m t),combine_rank k (lights_ready _ _ k _ n),fun X M h =>
    combine_meaning M (j X M) _ ?_⟩
  intro x
  rw [lights_eval _ _ _ n _ (j X M)]
  exact w X _ h x

theorem paired_bridge [Fintype A] [Fintype Q] [∀ i, Fintype (S i)]
    (width : 3 ≤ J.width) (h : Apart B q b)
    (sub : ∀ i t, Accept (B i) (q i) t → Accept U r t) (E : Alphabet (Letter J)) :
    ∃ (p : Mu (larger J) Unit Unit Empty) (z : Mu (larger (up J)) Unit Unit Empty),
      p.ranked Empty.elim ∧ z.ranked Empty.elim ∧ ∀ fin,
        FrameEquivalent false fin p z ∧ ¬ admitsBlank (up J) fin p ∧
        (HasSerialCover U r a B q b → admitsBlank J fin p ∧ minimumBlank J.width fin p) ∧
        (admitsBlank J fin p → Feasible J (Accept U r) (fun i => Accept (B i) (q i))) ∧
        (¬ Feasible J (Accept U r) (fun i => Accept (B i) (q i)) →
          minimumBlank (J.width+1) fin p) := by
  obtain ⟨p,n,g,t⟩ := marked_upper U r a B q b width h (first J) (next J)
  obtain ⟨z,k,w,_⟩ := marked_upper U r a B q b width h (second J) (first (up J))
  have rank := (unlabel_ranked E p).mpr n
  have trace : ∀ y : Board J, frameTrace E () (unlabel E p) (fun i => (y i,())) ↔
      tagged (J := J) (total (J := J) (decoder (Accept U r) (treeCert B q))) y :=
    fun y => (binary_roundtrip E (plain y) () p []).trans (t y)
  have low := fun fin => blank_least E _ rank trace fin
  have cover := extract_cover (treeCert B q) sub (tree_apart B q b h)
    (show Recognizes J (Accept U r) from ⟨_,inferInstance,U,r,fun _ => Iff.rfl⟩)
  refine ⟨_,unlabel E z,rank,(unlabel_ranked E z).mpr k,fun fin => ⟨?_,(low fin).2.2,?_,
    fun u => cover (blank_lower E _ rank trace u).1,fun no => (low fin).2.1 (fun x => no (cover x))⟩⟩
  · exact fun _ M _ => unlabel_equiv E p z (fun X F m x => (g X F m x).trans (w X F m x).symm) M
  · intro v
    obtain ⟨l,rl,el⟩ := marked_low U r a B q b width v
    have yes : admitsBlank J fin (unlabel E p) :=
      ⟨unlabel E l,(unlabel_ranked E l).mpr rl,fun _ M _ =>
        unlabel_equiv E l p (fun X F m x => (el X F m x).trans (g X F m x).symm) M⟩
    exact ⟨yes,(low fin).1 yes⟩

end SerialProof
end Index
