module
public import Index.ClockTransfer
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open Effective SyntaxCode
def FrameOutputs (J : Band) (P : Prop) (z : Trio) :=
  ∃ (p : Mu J Unit Bool Empty) (l : Mu (larger J) Unit Unit Empty)
      (d : Mu (larger (up J)) Unit Unit Empty),
    number listBool (· ≤ ·) p = z.1 ∧ number listUnit Eq l = z.2.1 ∧
    number listUnit Eq d = z.2.2 ∧ p.ranked Empty.elim ∧ l.ranked Empty.elim ∧
    d.ranked Empty.elim ∧ ∀ fin,
      FrameIncreasing false fin p ∧ FrameEquivalent false fin l d ∧ ¬ admitsBlank (up J) fin l ∧
      (P ↔ posAt fin p) ∧ (P ↔ admitsBlank J fin l) ∧
      (P ↔ minimumBlank J.width fin l) ∧ (¬ P ↔ minimumBlank (J.width+1) fin l)

theorem machine_reduction [Fintype Q] [Listable Q] [Fintype A] [Inhabited A] [Listable A]
    (width : 3 ≤ J.width) (M : MachineRule Q (Sheet A)) (a b c : A) :
    ∃ g f : ℕ → Trio, Computable g ∧ Computable f ∧ ∀ n,
      let s := loaded M (a :: b :: List.replicate n c)
      MachineTables J M s (n+2) (g n) ∧
      (∃ h : ValidCover J (g n), NeedsCover h ↔ Effective.Stops M s) ∧
      FrameOutputs J (Effective.Stops M s) (f n) := by
  let E : Alphabet (Letter J) := ⟨Finset.univ.toList,(false,pad J),by simp⟩
  let bl : Listing (Bare J) := ⟨Finset.univ.toList,by simp,inferInstance⟩
  let cl : Listing (Letter (up J) × Bool) := ⟨Finset.univ.toList,by simp,inferInstance⟩
  let U := coverCode width M
  let _ := enumerated U.states
  obtain ⟨L,S,v,B,q,h⟩ := witnesses_exist J M a b c
  let V := inputSign M a b c J
  have dis : ∀ n t, V n false t → ¬ V n true t :=
    fun n t u w => signs_apart (seed_valid J M _ (n+2)).2.1 t w u
  have sub : ∀ n i t, V n i t → Accept U.test U.start t := by
    rintro n i _ ⟨w,_,rfl⟩
    exact (U.spec _).mpr (forms_inclusion (Compile.enlarged_sub J M) w)
  obtain ⟨f,cf,m⟩ := live_outputs U.test U.start B q width E bl cl h dis sub
  obtain ⟨g,cg,k⟩ := boxed_machine_codes width M a b c
  refine ⟨g,f,cg,cf,?_⟩
  intro n s
  obtain ⟨_,tables,valid,_,iffStop⟩ := k n
  refine ⟨tables,⟨valid,?_,raw_cover width valid tables rfl⟩,?_⟩
  · rintro ⟨T,y,Y,u,b',cover⟩
    apply iffStop.mp
    let W := fun i => Accept (Y i) (u i)
    refine ⟨W,fun i => ⟨_,y i,Y i,u i,fun _ => Iff.rfl⟩,?_⟩
    have eq {K : Band} {R : Type} (D : Test K (Letter J) R) (e : Mode K R) (z) (t) :
        Win (mixed treeEdges t D e) true ([],z) ↔ Accept D z t :=
      functional_mixed (Equiv.refl _) (fun _ _ _ => Iff.rfl) t D z e
    have root := cover _ treeEdges tree_serial []
    refine ⟨fun t => ?_,fun i t w => ?_⟩
    · refine (eq _ (fun _ => false) _ t).symm.trans ((root.1 t).trans ?_)
      exact exists_congr (fun i => eq (Y i) (b' i) _ t)
    · have z := root.2 i t ((eq _ (fun _ => false) _ t).mpr w)
      exact ⟨(eq _ _ _ _).mp z.1,fun d => z.2 ((eq _ _ _ _).mpr d)⟩
  · obtain ⟨p,l,d,ep,el,ed,np,nl,nd,w⟩ := m n
    refine ⟨p,l,d,ep,el,ed,np,nl,nd,fun fin => ?_⟩
    obtain ⟨inc,eq,exc,yes,back,no⟩ := w fin
    have forward := fun z => yes (universal_box width U.test U.start U.spec (s := s) rfl z)
    have reverse : Feasible J (Accept U.test U.start) (V n) → Effective.Stops M s := by
      rw [show Accept U.test U.start = Compile.prescribed J M from
        funext fun t => propext (U.spec t)]
      exact (seed_cover width M s (n+2) rfl).mp
    refine ⟨inc,eq,exc,⟨fun z => (forward z).1,fun z => reverse (back (.inl z))⟩,
      ⟨fun z => (forward z).2.1,fun z => reverse (back (.inr z))⟩,
      ⟨fun z => (forward z).2.2,?_⟩,⟨fun z => no (fun a => z (reverse a)),?_⟩⟩
    · intro z
      by_contra bad
      obtain ⟨K,r,j⟩ := z.1
      exact (no (fun a => bad (reverse a))).2 K (by omega) j
    · exact fun z a => z.2 J (Nat.lt_succ_self _) (forward a).2.1

theorem frame_outputs (width : 3 ≤ J.width) (P : ℕ → Prop) (re : REPred P) :
    ∃ f : ℕ → Trio, Computable f ∧ ∀ n, FrameOutputs J (P n) (f n) := by
  obtain ⟨Y,R,i,j,k,M,a,b,c,w⟩ := loaded_source _ re
  let _ : Listable Y := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  let _ : Listable R := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  obtain ⟨_,f,_,cf,m⟩ := machine_reduction width M a b c
  exact ⟨f,cf,fun n => (propext (w n)) ▸ (m n).2.2⟩

end SerialProof
end Index
