module
public import Index.ClockCircuit
public import Index.InkWires
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open Mark
theorem noticeAt [Fintype Q] (B : Test J (Notice K) Q) (q : Q) (m : Bool)
    (p : OrderedTest rises B) :
    ∃ t : Mu J Bool (Notice K) Empty, SerialProof.Ready Empty.elim rises t ∧
      ∀ (X : Type) (M : Frame Bool (Notice K) X) x,
        interp M t Empty.elim x ↔ Win (choiceGame m M.edge M.label B) true (x,q) := by
  obtain ⟨t,n,u,e⟩ := mixed_formula B q (fun _ => m) (R := rises)
    (fun _ => ⟨rfl,fun _ => id⟩)
    (fun _ _ _ h k => ⟨h.1.trans k.1,fun i v => k.2 i (h.2 i v)⟩) p
  exact ⟨_,⟨n,u⟩,e⟩

theorem two_fit {b : Bool} (a : Pair K b) (w : 3 ≤ J.width) :
    ∃ f : Color K → Color J, Renames [a.low,a.high] f := by
  have l : a.low < a.high := Nat.lt_of_add_lt_add_left a.lt
  have o : [a.low,a.high].Pairwise (· < ·) := by simp [l]
  rcases start_parity K [a.low,a.high] J.lo with v|v
  · exact fit_rename _ o _ v le_rfl (by simp; omega)
  · exact fit_rename _ o _ v (by omega) (by simp; omega)

def raw (s : Notice K) : Request → Prop
  | .cert => s.2 (.inr none)
  | .hard i => s.2 (.inr (some (false,i)))
  | .predict i => s.2 (.inr (some (true,i)))

def messageFlags (b : Bool) (s : Notice K) := if b then adjusted (raw s) else flagsOf s

def ValidPoint (b : Bool) (v : Value) (l : Notice K) :=
  (l.2 (.inl false) ↔ v ≠ .bottom) ∧ (l.2 (.inl true) ↔ v = .top) ∧
    ∀ f, v = .letter f → Table f (messageFlags b l) ∧
      (b = true → ∀ Y, allow false (raw l) Y ↔ Adam f Y)

def directStep (K : Band) : Test (up K) (Notice K) Unit where
  delta _ z P := allow z.1.1 (raw z) (fun i => P (i,(),z.1.2))
  mono _ _ _ _ h := allow_mono (fun _ => id) (fun _ => h _)

theorem direct_linear : LinearDirections (directStep K) := by
  intro q a P h
  refine ⟨fun _ => ((),a.1.2),?_⟩
  simp only [directStep,and_true] at *
  exact h

theorem rise_raw {a b : Notice K} (h : rises a b) : ∀ i, raw a i → raw b i := by
  rintro (_|_|_) <;> exact h.2 _

def guard (b : Bool) (c : Pair K true) : Test K (Notice K) (Phase K) :=
  pull (guardTest c) (fun z => (z.1,messageFlags b z))

theorem guard_order (b : Bool) (c : Pair K true) : OrderedTest rises (guard b c) := by
  cases b
  · exact SerialProof.ordered_queries (guard_positive c)
  · intro q x y h P
    change (guardTest c).delta q (x.1,adjusted (raw x)) P →
      (guardTest c).delta q (y.1,adjusted (raw y)) P
    rw [← h.1]
    exact path_mono c q (x.1,false) (raw x) (raw y) P (rise_raw h)

def GameFit (b : Bool) (K J : Band) :=
  ∃ t : Mu J Bool (Notice K) Empty, SerialProof.Ready Empty.elim rises t ∧
    ∀ (X : Type) (M : Frame Bool (Notice K) X), serial M → ∀ (x : X) (v : X → Value),
      (∀ y, ValidPoint b (v y) (M.label y)) →
      (∀ t, Resolution M.edge x t → ∀ u, (M.label (t u)).1.1 = false →
        v (t u) = .letter (ordinary (v (t u)))) →
      (interp M t Empty.elim x ↔ SerialWin M.edge x (Prod.fst ∘ M.label) (ordinary ∘ v))

theorem guard_formula (b : Bool) (w : 3 ≤ J.width) (high : 3 ≤ K.width) :
    ∃ t : Mu J Bool (Notice K) Empty, SerialProof.Ready Empty.elim rises t ∧
      ∀ (X : Type) (M : Frame Bool (Notice K) X), serial M → ∀ (x : X) (v : X → Value),
      (∀ y, ValidPoint b (v y) (M.label y)) →
      (∀ t, Resolution M.edge x t → ∀ u, (M.label (t u)).1.1 = false →
        v (t u) = .letter (ordinary (v (t u)))) →
      (interp M t Empty.elim x ↔ ∀ t, Resolution M.edge x t →
        PathCheck ((Prod.fst ∘ M.label) ∘ t) ((ordinary ∘ v) ∘ t)) := by
  obtain ⟨c,adj⟩ := adjacent_pair high true
  obtain ⟨f,h⟩ := two_fit c w
  let B := guard b c
  have s : Supports B [c.low,c.high] := fun q a =>
    guard_support c q (a.1,messageFlags b a)
  have lin : LinearDirections (dualTest B) := fun q a =>
    linear_challenge c q (a.1,messageFlags b a)
  obtain ⟨p,n,z⟩ := noticeAt (widen B f) none false (fun q a d e P => guard_order b c q a d e (fun z => P (z.1,z.2.1,f z.2.2)))
  refine ⟨p,n,fun X M m x v k l => ?_⟩
  have ll : LinearDirections (dualTest (widen B f)) := linear_rename (dualTest B) lin (K := up J) f
  rw [z,all_choices m ll]
  refine forall_congr' fun t => imp_congr_right fun r => ?_
  have good : Valid ((Prod.fst ∘ M.label) ∘ t) ((ordinary ∘ v) ∘ t)
      ((messageFlags b ∘ M.label) ∘ t) :=
    fun u i => ((k _).2.2 _ (l t r u i)).1
  exact (rename_index s h _ none).trans (path_test adj good)

end OrderedGraph
end Index
