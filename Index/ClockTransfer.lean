module
public import Index.ClockCircuit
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

variable [∀ i, Fintype (S i)]

noncomputable def liveCombined (n : ℕ) (M : Frame Bool (Bare J) X) (x : X) :=
  attachGame M x (liveGame U r B q n (light M))

theorem live_tag (h : Witnesses B q V) (n : ℕ) {K : Band}
    {t : Probe J (Letter (up J))} (ht : liveSpec U r B q n t)
    {p : Ground J K} (g : ∀ (X : Type) (M : Frame Bool (Bare J) X) x,
      interp M p Empty.elim x ↔ attachGame M x (interp (light M) t Empty.elim)) :
    (∀ (X : Type) (M : Frame Bool (Bare J) X), FullEdges M.edge → ∀ x,
      interp M p Empty.elim x ↔ liveCombined U r B q n M x) ∧
    ∀ f, interp (plain f).frame p Empty.elim [] ↔
      tagged (J := J) (total (J := J) (decoder (Accept U r) (timedCert B q h n))) f := by
  have e (X : Type) (M : Frame Bool (Bare J) X) (m : FullEdges M.edge) (x : X) :
      interp M p Empty.elim x ↔ liveCombined U r B q n M x := by
    have v := funext fun y => propext (ht.2 X (light M) m y)
    rw [g,v]
    rfl
  refine ⟨e,fun f => ?_⟩
  rw [e _ _ tree_serial]
  have sub : liveGame U r B q n (light (plain f).frame) [false] ↔
      total (J := J) (decoder (Accept U r) (timedCert B q h n)) (subtree f [false]) := by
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
    exact (live_tree U r B q h n _).trans (visible_answer (timedCert B q h n) F)
  change (∃ y, y = [false] ∧ if (f []).1 then beacon (plain f).frame y = true
    else liveGame U r B q n (light (plain f).frame) y) ↔ _
  simp [beacon_tree,tagged,sub]


theorem live_outputs [Fintype Q] (width : 3 ≤ J.width) (E : Alphabet (Letter J))
    (bl : Listing (Bare J)) (cl : Listing (Letter (up J) × Bool))
    (h : Witnesses B q V) (dis : ∀ n t, V n false t → ¬ V n true t)
    (sub : ∀ n i t, V n i t → Accept U r t) :
    ∃ f : ℕ → ℕ × ℕ × ℕ, Computable f ∧ ∀ n,
      ∃ (p : Mu J Unit Bool Empty) (l : Mu (larger J) Unit Unit Empty)
          (d : Mu (larger (up J)) Unit Unit Empty),
        number listBool (· ≤ ·) p = (f n).1 ∧ number listUnit Eq l = (f n).2.1 ∧
        number listUnit Eq d = (f n).2.2 ∧ p.ranked Empty.elim ∧ l.ranked Empty.elim ∧
        d.ranked Empty.elim ∧ ∀ fin,
          FrameIncreasing false fin p ∧ FrameEquivalent false fin l d ∧ ¬ admitsBlank (up J) fin l ∧
          (boxFamily U r (V n) → posAt fin p ∧ admitsBlank J fin l ∧ minimumBlank J.width fin l) ∧
          (posAt fin p ∨ admitsBlank J fin l → Feasible J (Accept U r) (V n)) ∧
          (¬ Feasible J (Accept U r) (V n) → minimumBlank (J.width+1) fin l) := by
  obtain ⟨f,c,v⟩ := coded_upper E bl cl (first J) (next J) 0 (fun _ => rfl)
  obtain ⟨g,d,w⟩ := coded_upper E bl cl (second J) (first (up J)) 1 (fun _ => rfl)
  obtain ⟨t,ct,s⟩ := uniform_presentation U r B q cl width h dis
  let j := fun n => relNum cl Empty.elim (t n)
  have cj : Computable j := ct
  refine ⟨_,((serial_output_rec E cl listBool (· ≤ ·) J).pair (c.pair d)).to_comp.comp cj,fun n => ?_⟩
  have ht := s n
  let a := t n
  obtain ⟨p,hp,np,gp⟩ := v a ht.1
  obtain ⟨u,hu,nu,gu⟩ := w a ht.1
  have pr := (unlabel_ranked E p).mpr np
  have tr := (unlabel_ranked E a).mpr ht.1
  have eq : ∀ s, frameTrace E false (unlabel E a) s ↔ exposed (J := J) (Accept U r) (timedCert B q h n) s :=
    fun s => (binary_roundtrip E (treeSystem s) false a []).trans
      ((ht.2 _ _ tree_serial []).trans (live_tree U r B q h n s))
  obtain ⟨same,tree⟩ := live_tag U r B q h n ht gp
  have trace : ∀ y : Board J, frameTrace E () (unlabel E p) (fun i => (y i,())) ↔
      tagged (J := J) (total (J := J) (decoder (Accept U r) (timedCert B q h n))) y :=
    fun y => (binary_roundtrip E (plain y) () p []).trans (tree y)
  have low := fun fin => blank_least E _ pr trace fin
  have test : Recognizes J (Accept U r) := ⟨_,inferInstance,U,r,fun _ => Iff.rfl⟩
  have cover := extract_cover (timedCert B q h n) (sub n) (dis n) test
  refine ⟨_,_,_,(serial_output_exact E cl listBool (· ≤ ·) a).symm,hp,hu,tr,pr,
    (unlabel_ranked E u).mpr nu,fun fin => ⟨?_,?_,(low fin).2.2,?_,?_,
      fun no => (low fin).2.1 (fun x => no (cover x))⟩⟩
  · intro X M N _ e k x
    apply unlabel_increases E a _ M N e k x
    intro Y D F m j i y l
    have mf : FullEdges F.edge := j ▸ (show FullEdges D.edge from m)
    exact (ht.2 Y F mf y).mpr (live_order U r B q n D F m j i y ((ht.2 Y D m y).mp l))
  · exact fun _ M _ => unlabel_equiv E p u (fun X F _ x => (gp X F x).trans (gu X F x).symm) M
  · intro y
    obtain ⟨z,k,jz⟩ := live_positive U r B q cl width h n y
    obtain ⟨m,g',d'⟩ := marker_formula J
    let l := combine m (lights (SerialProof.same J) m z)
    have rl := combine_rank g' (lights_ready (SerialProof.same J) _ g' z k)
    have el (X : Type) (M : Frame Bool (Bare J) X) (full : FullEdges M.edge) :
        ∀ x, interp M l Empty.elim x ↔ liveCombined U r B q n M x := by
      refine combine_meaning M (d' X M) _ ?_
      intro x
      rw [lights_eval _ _ _ k _ (d' X M)]
      exact jz.2 X _ full x
    have yes : admitsBlank J fin (unlabel E p) :=
      ⟨unlabel E l,(unlabel_ranked E l).mpr rl,fun _ M _ =>
        unlabel_equiv E l p (fun X F m x => (el X F m x).trans (same X F m x).symm) M⟩
    exact ⟨⟨unlabel E z,⟨(unlabel_ranked E z).mpr k.1,unlabel_positive _ E z k.2⟩,
      fun _ M _ => unlabel_equiv E z a (fun X F m x =>
        (jz.2 X F m x).trans (ht.2 X F m x).symm) M⟩,yes,(low fin).1 yes⟩
  · rintro (⟨y,k,l⟩|l)
    · exact serial_lower (timedCert B q h n) test (sub n) (dis n) E _ tr eq k l
    · exact cover (blank_lower E _ pr trace l).1


end SerialProof
end Index
