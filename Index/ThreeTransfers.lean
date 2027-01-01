module
public import Index.SerialOutputs
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open SyntaxCode Effective
variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (L i) (S i))

def Presents [Fintype A] [∀ i, Fintype (S i)] (t : Probe J (Letter (up J))) :=
  t.ranked Empty.elim ∧ ∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
    interp M t Empty.elim x ↔ onGraph U r a B q Finset.univ.toList M x

theorem presentation_exists [Fintype A] [Fintype Q] [∀ i, Fintype (S i)]
    (width : 3 ≤ J.width) (h : Apart B q b) :
    ∃ t, Presents U r a B q t :=
  serial_ordinary U r a B q b width _ h

theorem consistent_tag [Fintype A] [∀ i, Fintype (S i)] {K : Band}
    {t : Probe J (Letter (up J))} (ht : Presents U r a B q t)
    {p : Ground J K} (g : ∀ (X : Type) (M : Frame Bool (Bare J) X) x,
      interp M p Empty.elim x ↔ attachGame M x (interp (light M) t Empty.elim)) :
    (∀ (X : Type) (M : Frame Bool (Bare J) X), FullEdges M.edge → ∀ x,
      interp M p Empty.elim x ↔ combined U r a B q M x) ∧
    ∀ f, interp (plain f).frame p Empty.elim [] ↔
      tagged (J := J) (total (J := J) (decoder (Accept U r) (treeCert B q))) f := by
  have e (X : Type) (M : Frame Bool (Bare J) X) (m : FullEdges M.edge) (x : X) :
      interp M p Empty.elim x ↔ combined U r a B q M x := by
    have v := funext fun y => propext (ht.2 X (light M) m y)
    rw [g,v]
    rfl
  refine ⟨e,fun f => ?_⟩
  rw [e _ _ tree_serial]
  have sub : onGraph U r a B q Finset.univ.toList (light (plain f).frame) [false] ↔
      total (J := J) (decoder (Accept U r) (treeCert B q)) (subtree f [false]) := by
    let F := subtree f [false]
    have fe : light (plain F).frame = (treeSystem (visible (W (J := J)) F)).frame :=
      congrArg (fun l => (⟨l,treeEdges⟩ : LampFrame (Letter (up J)) Addr))
        (show (light (plain F).frame).label = visible (W (J := J)) F from
          funext fun u => Prod.ext rfl (beacon_tree F u))
    have bis : Bisim (light (plain F).frame) (light (plain f).frame)
        (fun i y => i ++ [false] = y) := by
      constructor
      · rintro i _ rfl
        refine Prod.ext rfl ?_
        change beacon (plain F).frame i = beacon (plain f).frame (i ++ [false])
        rw [beacon_tree,beacon_tree]
        simp [F,descend_twice]
      · rintro i _ rfl d _ rfl; exact ⟨_,rfl,rfl⟩
      · rintro i _ rfl d _ rfl; exact ⟨_,rfl,rfl⟩
    rw [← ht.2 _ _ tree_serial,← bisim_closed bis t (x := []) (y := [false]) rfl,
      ht.2 _ _ tree_serial,fe]
    exact (functional_restriction U r a B q _).trans (visible_answer (treeCert B q) F)
  change (∃ y, y = [false] ∧ if (f []).1 then beacon (plain f).frame y = true
    else onGraph U r a B q Finset.univ.toList (light (plain f).frame) y) ↔ _
  simp [beacon_tree,tagged,sub]

def posAt (fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ w : Mu J Unit Bool Empty, Ready Empty.elim (· ≤ ·) w ∧ FrameEquivalent false fin w p

theorem three_outputs (width : 3 ≤ J.width) (E : Alphabet (Letter J)) (bl : Listing (Bare J))
    (cl : Listing (Letter (up J) × Bool)) :
    ∃ f : ℕ → ℕ × ℕ × ℕ, Primrec f ∧
    ∀ {A Q : Type} {L : Bool → Band} {S : Bool → Type}
      [Fintype A] [Fintype Q] [∀ i, Fintype (S i)]
      (U : Test J A Q) (r : Q) (a : Mode J Q)
      (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (L i) (S i)),
      Apart B q b → (∀ i t, Accept (B i) (q i) t → Accept U r t) →
      ∀ t, Presents U r a B q t →
      let z := f (relNum cl Empty.elim t)
      ∃ (p : Mu J Unit Bool Empty) (l : Mu (larger J) Unit Unit Empty)
          (d : Mu (larger (up J)) Unit Unit Empty),
        number listBool (· ≤ ·) p = z.1 ∧ number listUnit Eq l = z.2.1 ∧
        number listUnit Eq d = z.2.2 ∧ p.ranked Empty.elim ∧ l.ranked Empty.elim ∧
        d.ranked Empty.elim ∧ ∀ fin,
          FrameIncreasing false fin p ∧ FrameEquivalent false fin l d ∧ ¬ admitsBlank (up J) fin l ∧
          (HasSerialCover U r a B q b → posAt fin p ∧ admitsBlank J fin l ∧ minimumBlank J.width fin l) ∧
          (posAt fin p ∨ admitsBlank J fin l → Feasible J (Accept U r) (fun i => Accept (B i) (q i))) ∧
          (¬ Feasible J (Accept U r) (fun i => Accept (B i) (q i)) → minimumBlank (J.width+1) fin l) := by
  obtain ⟨f,c,v⟩ := coded_upper E bl cl (first J) (next J) 0 (fun _ => rfl)
  obtain ⟨g,d,w⟩ := coded_upper E bl cl (second J) (first (up J)) 1 (fun _ => rfl)
  refine ⟨_,(serial_output_rec E cl listBool (· ≤ ·) J).pair (c.pair d),?_⟩
  intro A Q L S _ _ _ U r a B q b h sub t ht z
  obtain ⟨p,hp,np,gp⟩ := v t ht.1
  obtain ⟨u,hu,nu,gu⟩ := w t ht.1
  have pr := (unlabel_ranked E p).mpr np
  have tr := (unlabel_ranked E t).mpr ht.1
  have eq : ∀ s, frameTrace E false (unlabel E t) s ↔ exposed (J := J) (Accept U r) (treeCert B q) s :=
    fun s => (binary_roundtrip E (treeSystem s) false t []).trans
      ((ht.2 _ _ tree_serial []).trans (functional_restriction U r a B q s))
  obtain ⟨same,tree⟩ := consistent_tag U r a B q ht gp
  have trace : ∀ y : Board J, frameTrace E () (unlabel E p) (fun i => (y i,())) ↔
      tagged (J := J) (total (J := J) (decoder (Accept U r) (treeCert B q))) y :=
    fun y => (binary_roundtrip E (plain y) () p []).trans (tree y)
  have low := fun fin => blank_least E _ pr trace fin
  have test : Recognizes J (Accept U r) := ⟨_,inferInstance,U,r,fun _ => Iff.rfl⟩
  have dis := tree_apart B q b h
  have cover := extract_cover (treeCert B q) sub dis test
  refine ⟨_,_,_,(serial_output_exact E cl listBool (· ≤ ·) t).symm,hp,hu,tr,pr,
    (unlabel_ranked E u).mpr nu,fun fin => ⟨?_,?_,(low fin).2.2,?_,?_,
      fun no => (low fin).2.1 (fun x => no (cover x))⟩⟩
  · intro X M N _ e k x
    apply unlabel_increases E t _ M N e k x
    intro Y D F m j i y l
    have mf : FullEdges F.edge := j ▸ (show FullEdges D.edge from m)
    exact (ht.2 Y F mf y).mpr (graph_monotone U r a B q _ D F m j i y ((ht.2 Y D m y).mp l))
  · exact fun _ M _ => unlabel_equiv E p u (fun X F _ x => (gp X F x).trans (gu X F x).symm) M
  · intro y
    obtain ⟨l,rl,el⟩ := marked_low U r a B q b width y
    have yes : admitsBlank J fin (unlabel E p) :=
      ⟨unlabel E l,(unlabel_ranked E l).mpr rl,fun _ M _ =>
        unlabel_equiv E l p (fun X F m x => (el X F m x).trans (same X F m x).symm) M⟩
    obtain ⟨T,f,Y,i,j,x⟩ := y
    obtain ⟨k,rk,_,a'⟩ := positive_one_relation U r a B q b Y i j width Finset.univ.toList x E
    exact ⟨⟨k,rk,fun X M _ => a' t ht.2 X M⟩,yes,(low fin).1 yes⟩
  · rintro (⟨y,k,l⟩|l)
    · exact serial_lower (treeCert B q) test sub dis E _ tr eq k l
    · exact cover (blank_lower E _ pr trace l).1

end SerialProof
end Index
