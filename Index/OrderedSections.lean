module
public import Index.OrderedMinimum
public import Index.OrderedSelector
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open SyntaxCode Effective

theorem eq_bit {V : Type} (p : Mu J Unit Bool V) : p.positive Eq := by
  induction p with
  | atom => exact fun _ _ g => by rw [g]; exact id
  | var => trivial
  | conj _ _ i j | disj _ _ i j => exact ⟨i,j⟩
  | dia _ _ i | box _ _ i | bind _ _ i => exact i

theorem first_half (E : Alphabet (Letter (up K))) {fin : Bool} {b : Bool}
    (p t : Probe J (Letter (up K))) (n : (select p t).ranked Empty.elim)
    (h : Admits G b fin (unlabel E (select p t))) (i : Bool) :
    OrderedLanguage (varyBit (if b then (· ≤ ·) else Eq : Bool → Bool → Prop)) G
      (fun x : Tree (Letter (up K) × Bool) => interp (treeSystem x).frame (if i then p else t) Empty.elim []) := by
  obtain ⟨q,m,k,v⟩ := h
  have z := (decides_equivalence listBool m ((unlabel_ranked E _).mpr n) false false).mp
    ((decides_equivalence listBool m ((unlabel_ranked E _).mpr n) false fin).mpr v)
  have g : q.positive (if b then (· ≤ ·) else Eq : Bool → Bool → Prop) := by
    cases b
    · exact eq_bit q
    · exact k rfl
  obtain ⟨D,f,B,r,l,w⟩ := frame_pull_order E false _ q m g
  let a : Letter (up K) × Bool := ((i,base K),false)
  let F := sectionFn B r a (fun _ => True)
  refine ⟨_,inferInstanceAs (Fintype (Option D)),rootTest B F,none,?_,fun x => ?_⟩
  · rintro (_|u) e d y P
    · exact F.mono _ _ (fun s => l s e d y _)
    · exact l u e d y _
  have eq (y) : Accept B r (joinAt a x y) ↔
      interp (treeSystem x).frame (if i then p else t) Empty.elim [] :=
    (w _).trans ((z _ (encodeFrame E (treeSystem (joinAt a x y)) false)
      (by simp [InClass]) (original E [])).trans ((binary_roundtrip _ _ _ _ _).trans
        (select_section p t i x y)))
  rw [root_exact]
  exact ⟨fun ⟨y,_,u⟩ => (eq y).mp ((join_exact B r _ _ _).mpr u),
    fun u => ⟨x,trivial,(join_exact B r _ _ _).mp ((eq x).mpr u)⟩⟩

theorem ordinary_lower (E : Alphabet (Letter (up K))) {fin : Bool}
    (p t : Probe J (Letter (up K))) (n : (select p t).ranked Empty.elim)
    (k : SectionGame (K := K) p) :
    ¬ Admits (up J) false fin (unlabel E (select p t)) := by
  intro h
  obtain ⟨a,v⟩ := k
  obtain ⟨Q,f,B,r,_,w⟩ := first_half E p t n h true
  exact shift_exclusion J ⟨Q,f,pull B (fun y => (a y,false)),r,
    fun g => (w (fun u => (a (g u),false))).trans (v g)⟩

theorem positive_lower (E : Alphabet (Letter (up K))) {fin : Bool}
    (p t : Probe J (Letter (up K))) (n : (select p t).ranked Empty.elim)
    {P : View K → Prop} (w : ∀ x, interp (treeSystem x).frame t Empty.elim [] ↔ P x)
    (h : Admits K true fin (unlabel E (select p t))) :
    PositiveLetter K (codedBit P) := by
  obtain ⟨Q,f,B,r,k,e⟩ := first_half E p t n h false
  exact coded_positive ⟨Q,f,B,r,fun q a =>
    k q (a,false) (a,true) ⟨rfl,show false ≤ true by decide⟩,fun x => (e x).trans (w x)⟩

theorem positive_upper (E : Alphabet (Letter (up K))) {fin : Bool}
    (p t : Probe J (Letter (up K))) (s : Palette J G) (g : Green p)
    {z : Probe G (Letter (up K))} (k : Green z)
    (w : ∀ (X : Type) (M : LampFrame (Letter (up K)) X), FullEdges M.edge → ∀ x,
      interp M z Empty.elim x ↔ interp M t Empty.elim x) :
    Admits G true fin (unlabel E (select p t)) := by
  have m := select_ready (color_ready s g) k
  exact ⟨_,(unlabel_ranked E _).mpr m.1,fun _ => unlabel_positive _ E _ m.2,
    fun _ M _ => unlabel_equiv E _ _ (fun X N l =>
      select_equiv N (fun y => by rw [reband_eval]) (w X N l)) M⟩

end OrderedGraph
end Index
