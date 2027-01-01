module
public import Index.MixedFormula
public import Index.Marked
public import Index.Possible
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

structure Field (J : Band) (X : Type) where
  e : Edges X
  full : FullEdges e
  root : X
  g : X → Letter (up J)

-- When Adam's moves are marked, Eve can choose realizations everywhere.
-- When Eve's moves are marked the opponent resolves every direction.
def outcome (b : Bool) (F : Field J X) (d : X → Bool) :=
  if b then ∀ t, Resolution F.e F.root t → result b (F.g ∘ t) (d ∘ t)
  else ∃ t, Resolution F.e F.root t ∧ result b (F.g ∘ t) (d ∘ t)

def treeField (g : Board (up J)) : Field J Addr := ⟨treeEdges,tree_serial,[],g⟩

theorem outcome_tree (b : Bool) (g : Board (up J)) (d : Tree Bool) :
    outcome b (treeField g) d ↔ result b g d := by
  have e (t : Tree Addr) : Resolution treeEdges [] t ↔ t = id := by
    constructor
    · intro h
      funext u
      induction u with
      | nil => exact h.1
      | cons i u ih => exact (show t (i::u) = i::t u from h.2 u i).trans (congrArg (i :: ·) ih)
    · rintro rfl
      exact ⟨rfl,fun _ _ => rfl⟩
  cases b <;> simp [outcome,treeField,e]

theorem linear_rename (B : Test J A Q) (lin : LinearDirections B) (f : Color J → Color K) :
    LinearDirections (widen B f) := by
  intro q a P h
  obtain ⟨u,r⟩ := lin q a (fun z => P (z.1,z.2.1,f z.2.2)) h
  refine ⟨fun i => ((u i).1,f (u i).2),B.mono _ _ _ _ ?_ r⟩
  intro z t
  exact ⟨t.1,congrArg (fun p : Q × Color J => (p.1,f p.2)) t.2⟩

theorem double_linear {B : Test J A Q} (lin : LinearDirections B) :
    LinearDirections (dualTest (dualTest B)) := by
  intro q a P h
  simp only [dualTest,not_not] at h ⊢
  exact lin _ _ _ h

theorem two_linear {B : Test J A Q} {l : List (Color J)} (s : Supports B l)
    (o : l.Pairwise (· < ·)) (short : l.length < K.width)
    {b : Bool} (lin : if b then LinearDirections B else LinearDirections (dualTest B))
    (q : Q) :
    ∃ C : Test K A Q, (if b then LinearDirections C else LinearDirections (dualTest C)) ∧
      ∀ t, Accept C q t ↔ Accept B q t := by
  obtain ⟨f,h⟩ : ∃ f : Color J → Color K, Renames l f := by
    rcases start_parity J l K.lo with v|v
    · exact fit_rename _ o _ v le_rfl (by omega)
    · exact fit_rename _ o _ v (by omega) (by omega)
  refine ⟨_,?_,fun t => rename_index s h t q⟩
  cases b
  · exact linear_rename (dualTest B) lin (K := up K) f
  · exact linear_rename B lin f

-- For either sign we first produce the existential (one-path) test.
theorem single_path (high : 3 ≤ J.width) (b : Bool) :
    ∃ (Y : Type) (_ : Fintype Y) (B : Test (if b then up J else J) (Marked J) Y)
      (q : Y) (l : List (Color (if b then up J else J))),
      LinearDirections B ∧ Supports B l ∧ l.Pairwise (· < ·) ∧ l.length = 2 ∧
      ∀ g d, Accept B q (withMarks g d) ↔ (result b g d ↔ b = false) := by
  cases b
  · obtain ⟨a,h⟩ := adjacent_pair high false
    let f := fun z : Marked J => (z.1,fixedFlags z.2)
    have p : a.low < a.high := Nat.lt_of_add_lt_add_left a.lt
    refine ⟨_,inferInstance,pull (forecast a) f,none,[a.low,a.high],
      fun q z => linear_forecast a q (f z),fun q z => forecast_support a q (f z),
      by simp [p],rfl,fun g d => ?_⟩
    exact (fixed_forecast a h g d).trans (by simp)
  · obtain ⟨a,h⟩ := adjacent_pair (J := up J) high false
    let f := fun z : Marked J => (((!z.1.1,z.1.2) : Letter (up (up J))),fixedFlags z.2)
    have p : a.low < a.high := Nat.lt_of_add_lt_add_left a.lt
    refine ⟨_,inferInstance,pull (forecast a) f,none,[a.low,a.high],
      fun q z => linear_forecast a q (f z),fun q z => forecast_support a q (f z),
      by simp [p],rfl,fun g d => ?_⟩
    exact (fixed_forecast a h (dualGame g) d).trans ((restricted_flip g d).trans (by simp))

theorem marked_observation (high : 3 ≤ J.width) (width : 3 ≤ K.width) (b v : Bool) :
    ∃ (Y : Type) (_ : Fintype Y) (B : Test K (Marked J) Y) (q : Y) (mode : Bool),
      ∀ (X : Type) (F : Field J X) (d : X → Bool),
      Win (choiceGame mode F.e (fun x => (F.g x,d x)) B) true (F.root,q) ↔
        (outcome b F d ↔ v = true) := by
  obtain ⟨Y,f,B,q,l,lin,s,o,k,t⟩ := single_path high b
  have small : l.length < K.width := by omega
  by_cases z : v = !b
  · obtain ⟨C,r,a⟩ := two_linear s o small (b := true) lin q
    refine ⟨Y,f,C,q,true,fun X F d => ?_⟩
    rw [choices_exact F.full r]
    have eq (u : Tree X) :
        Accept C q ((fun x => (F.g x,d x)) ∘ u) ↔ (result b (F.g ∘ u) (d ∘ u) ↔ b = false) :=
      (a _).trans (t _ _)
    simp only [eq,z,outcome]
    cases b <;> simp
  · have same : v = b := by cases v <;> cases b <;> simp_all
    have ds : Supports (dualTest B) l := fun x a _ _ h n e =>
      n (s x a _ _ (fun w e y v => y (h w e v)) e)
    obtain ⟨C,r,a⟩ := two_linear ds o small (b := false) (double_linear lin) q
    refine ⟨Y,f,C,q,false,fun X F d => ?_⟩
    rw [all_choices F.full r]
    have eq (u : Tree X) :
        Accept C q ((fun x => (F.g x,d x)) ∘ u) ↔ ¬ (result b (F.g ∘ u) (d ∘ u) ↔ b = false) :=
      (a _).trans ((negative_exact B q _).trans (not_congr (t _ _)))
    simp only [eq,same,outcome]
    cases b <;> simp

def selectAt (B : Test K (A × Bool) Q) : Test K (A × (Bool → Prop)) Q where
  delta q a P := ∃ i, a.2 i ∧ B.delta q (a.1,i) P
  mono _ _ _ _ m := fun ⟨i,h,w⟩ => ⟨i,h,B.mono _ _ _ _ m w⟩

theorem select_at_mono (B : Test K (A × Bool) Q) (q : Q) (m : Bool)
    (g : X → A) (x : X) {s t : X → Bool → Prop} (h : ∀ y i, s y i → t y i) :
    Win (choiceGame m e (fun y => (g y,s y)) (selectAt B)) true (x,q) →
    Win (choiceGame m e (fun y => (g y,t y)) (selectAt B)) true (x,q) :=
  increasing (fun z _ ⟨i,a,w⟩ => ⟨i,h z.1 i a,w⟩)

theorem select_at_exact (B : Test K (A × Bool) Q) (q : Q) (m : Bool)
    (g : X → A) (x : X) (d : X → Bool) :
    Win (choiceGame m e (fun y => (g y,(· = d y))) (selectAt B)) true (x,q) ↔
    Win (choiceGame m e (fun y => (g y,d y)) B) true (x,q) := by
  constructor
  · apply increasing
    rintro z _ ⟨_,rfl,w⟩
    exact w
  · exact increasing (fun z _ w => ⟨_,rfl,w⟩)

end SerialProof
end Index

