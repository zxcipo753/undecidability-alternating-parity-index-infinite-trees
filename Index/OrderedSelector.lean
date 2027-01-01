module
public import Index.OrderedPresentation
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open SyntaxCode Effective
def SectionGame (p : Probe J (Letter (up K))) :=
  ∃ a : Letter J → Letter (up K), ∀ t : Board J,
    interp (treeSystem (fun u => (a (t u),false))).frame p Empty.elim [] ↔ Index.W t

theorem selector_game (lt : J.width < K.width) :
    ∃ p : Probe J (Letter (up K)), Green p ∧ SectionGame (K := K) p := by
  let a := fun x : Letter J => ((x.1,⟨x.2.val,lt_trans x.2.isLt lt⟩) : Letter (up K))
  have inj : Function.Injective a := by
    rintro ⟨u,i⟩ ⟨v,j⟩ h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun z => z.2.val) h
    exact Prod.ext h1 (Fin.ext h2)
  let _ : Nonempty (Letter J) := ⟨(false,base J)⟩
  let b := Function.invFun a
  obtain ⟨Q,f,B,q,h⟩ := game_test J
  let C := pull B (fun x : Letter (up K) × Bool => b x.1)
  have inc : OrderedTest (varyBit (· ≤ ·)) C := by
    intro r x y e P
    simp only [C,pull,e.1]
    exact id
  obtain ⟨p,n,k,g⟩ := mixed_formula C q (fun _ => true)
    (fun _ => ⟨rfl,le_rfl⟩) (fun _ _ _ s v => ⟨s.1.trans v.1,s.2.trans v.2⟩) inc
  refine ⟨p,⟨n,k⟩,a,fun t => ?_⟩
  let x := fun u => (a (t u),false)
  rw [g]
  refine (functional_mixed (e := treeEdges) (Equiv.refl _) (fun _ _ _ => Iff.rfl)
    x C q (fun _ => true)).trans ?_
  change Accept B q (fun u => b (a (t u))) ↔ _
  rw [show (fun u => b (a (t u))) = t from funext fun i => Function.leftInverse_invFun inj _]
  exact h t

def select (p t : Probe J (Letter (up K))) : Probe J (Letter (up K)) :=
  .disj (.conj (.atom (fun z => z.1.1)) (.dia false p))
    (.conj (.atom (fun z => !z.1.1)) (.dia false t))

theorem select_ready {p t : Probe J (Letter (up K))} (g : Green p) (h : Green t) :
    Green (select p t) :=
  green_or (green_and ⟨trivial,fun _ _ e => by dsimp only; rw [e.1]; exact id⟩ g)
    (green_and ⟨trivial,fun _ _ e => by dsimp only; rw [e.1]; exact id⟩ h)

theorem select_number (al : Listing (Letter (up K) × Bool))
    (p : Probe J (Letter (up K))) {t : ℕ → Probe J (Letter (up K))} (c : Numbered al t) :
    Numbered al (fun n => select p (t n)) :=
  node_comp 3 (.const _) (node_comp 2 (.const _) (node_comp 4 c (.const _)))

theorem select_equiv {p t : Probe J (Letter (up K))} {v w : Probe G (Letter (up K))}
    (M : LampFrame (Letter (up K)) X)
    (h : ∀ y, interp M p Empty.elim y ↔ interp M v Empty.elim y)
    (g : ∀ y, interp M t Empty.elim y ↔ interp M w Empty.elim y) (x : X) :
    interp M (select p t) Empty.elim x ↔ interp M (select v w) Empty.elim x := by
  simp only [select,interp,OrderHom.coe_mk]
  exact or_congr (and_congr Iff.rfl (exists_congr fun y => and_congr Iff.rfl (h y)))
    (and_congr Iff.rfl (exists_congr fun y => and_congr Iff.rfl (g y)))

theorem select_section (p t : Probe J (Letter (up K))) (b : Bool) (x y : View K) :
    interp (treeSystem (joinAt ((b,base K),false) x y)).frame (select p t) Empty.elim [] ↔
      interp (treeSystem x).frame (if b then p else t) Empty.elim [] := by
  let z := joinAt ((b,base K),false) x y
  have h : Bisim (treeSystem x).frame (treeSystem z).frame (fun i y => i ++ [false] = y) := by
    constructor
    · rintro i _ rfl
      exact congrFun (show subtree z [false] = x from join_parts.2.1).symm i
    · rintro i _ rfl d _ rfl; exact ⟨_,rfl,rfl⟩
    · rintro i _ rfl d _ rfl; exact ⟨_,rfl,rfl⟩
  have w (a : Probe J (Letter (up K))) :
      interp (treeSystem z).frame (.dia false a) Empty.elim [] ↔
      interp (treeSystem x).frame a Empty.elim [] := by
    change (∃ u, u = [false] ∧ interp (treeSystem z).frame a Empty.elim u) ↔ _
    rw [exists_eq_left]
    exact (bisim_closed h a (x := []) rfl).symm
  change ((b = true ∧ interp (treeSystem z).frame (.dia false p) Empty.elim []) ∨
    ((!b) = true ∧ interp (treeSystem z).frame (.dia false t) Empty.elim [])) ↔ _
  cases b <;> simp [w]

end OrderedGraph
end Index
