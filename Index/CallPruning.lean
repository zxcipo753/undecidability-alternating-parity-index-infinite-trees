module
public import Index.BoxInstances
public import Index.SerialRecovery
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 700000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

-- Each game address gets a fresh choice of its argument, even if two
-- addresses happen to project to the same point of the serial graph.
inductive Pruned : Call J X Q A → Expression (up J) Q A → Prop where
  | leaf {w : Leaf X Q A} {d : Word Q A}
      (p : Path w.e w.l w.root d) : Pruned (.leaf w) (.leaf d)
  | merge {f : X → Call J X Q A} {y : X} {a}
      (r : Pruned (f y) a) : Pruned (.merge f) a
  | neg {v : Call J X Q A} {a} (r : Pruned v a) : Pruned (.neg v) (.neg a)
  | game {b : Bool} {F : Field J X} {f : X → Call J X Q A} {t : Tree X} {a}
      (s : Resolution F.e F.root t) (r : ∀ u, Pruned (f (t u)) (a u)) :
      Pruned (.game b F f) (.call b (F.g ∘ t) a)

theorem pass_path {l : X → Option A} {P : List A → Prop} {x : X}
    (m : FullEdges e) (h : Pass false e l P x) : ∃ t, Path e l x t ∧ P t := by
  induction h with
  | done d a => exact ⟨[],.done d,a⟩
  | @more P x a S d r _ ih =>
    obtain ⟨y,v⟩ := m x false
    obtain ⟨t,w,k⟩ := ih y (r _ v)
    exact ⟨_,.more d v w,k⟩

theorem resolve_outcome (b : Bool) (F : Field J X) (d : X → Bool) :
    ∃ t, Resolution F.e F.root t ∧ (result b (F.g ∘ t) (d ∘ t) ↔ outcome b F d) := by
  obtain ⟨u,h⟩ := some_resolution F.full F.root
  cases b
  · by_cases k : outcome false F d
    · obtain ⟨t,s,w⟩ := k
      exact ⟨t,s,iff_of_true w ⟨t,s,w⟩⟩
    exact ⟨u,h,iff_of_false (fun w => k ⟨u,h,w⟩) k⟩
  · by_cases k : outcome true F d
    · exact ⟨u,h,iff_of_true (k u h) k⟩
    have v : ¬ ∀ t, Resolution F.e F.root t → result true (F.g ∘ t) (d ∘ t) := k
    push Not at v
    obtain ⟨t,s,w⟩ := v
    exact ⟨t,s,iff_of_false w k⟩

-- A serial possibility is witnessed on one resolved expression. No
-- finite-state assumption on the leaf predicate is needed.
theorem prune_may [Nonempty X] (Y : Word Q A → Bool → Prop)
    (v : Call J X Q A) (i : Bool) (h : may Y v i) :
    ∃ a, Pruned v a ∧ Possible Y a i := by
  induction v generalizing i with
  | leaf w =>
    have k : ∃ d, Path w.e w.l w.root d ∧ Y d i := by
      cases i
      · exact pass_path w.full h
      · exact pass_some.mp h
    obtain ⟨d,p,z⟩ := k
    exact ⟨_,.leaf p,z⟩
  | neg _ ih =>
    obtain ⟨a,p,z⟩ := ih _ h
    exact ⟨_,.neg p,z⟩
  | merge f ih =>
    obtain ⟨y,r⟩ : ∃ y, may Y (f y) i := by
      cases i
      · obtain ⟨x⟩ := ‹Nonempty X›
        exact ⟨x,h x⟩
      · exact h
    obtain ⟨a,p,z⟩ := ih y i r
    exact ⟨a,.merge p,z⟩
  | game b F f ih =>
    obtain ⟨d,s,w⟩ := h
    obtain ⟨t,r,g⟩ := resolve_outcome b F d
    choose a p z using fun u => ih (t u) _ (s (t u))
    exact ⟨_,.game r p,d ∘ t,z,g.trans w⟩

def FullCall : Call J X Q A → Prop
  | .leaf w => Stops w.e w.l w.root
  | .neg v => FullCall v
  | .merge f => ∀ y, FullCall (f y)
  | .game _ F f => ∀ y, FullCall (f y) ∧ ∃ t, Resolution F.e F.root t ∧ ∃ u, t u = y

theorem pruning_exists [Nonempty X] (v : Call J X Q A) (g : FullCall v) :
    ∃ a, Pruned v a := by
  induction v with
  | leaf w =>
    obtain ⟨d,r,_⟩ := pass_path w.full g
    exact ⟨_,.leaf r⟩
  | neg _ ih =>
    obtain ⟨a,r⟩ := ih g
    exact ⟨_,.neg r⟩
  | merge _ ih =>
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨a,r⟩ := ih x (g x)
    exact ⟨_,.merge r⟩
  | game b F f ih =>
    obtain ⟨t,s⟩ := some_resolution F.full F.root
    choose a p using fun u => ih (t u) (g _).1
    exact ⟨_,.game s p⟩

theorem pruning_all [Nonempty X] (v : Call J X Q A) (g : FullCall v)
    (P : Word Q A → Prop) :
    All P v ↔ ∀ a, Pruned v a → AllLeaves P a := by
  constructor
  · intro h a p
    clear g
    induction p with
    | leaf r => exact pass_all h _ r
    | merge _ ih => exact ih (h _)
    | neg _ ih => exact ih h
    | game _ _ ih => exact fun u => ih u (h _)
  · induction v with
    | leaf w => exact fun h => pass_iff.mpr ⟨g,fun d p => h _ (.leaf p)⟩
    | neg _ ih => exact fun h => ih g (fun a p => h (.neg a) (.neg p))
    | merge _ ih => exact fun h y => ih y (g y) (fun a p => h _ (.merge p))
    | game b F f ih =>
      intro h y
      obtain ⟨gy,t,s,u,rfl⟩ := g y
      apply ih _ gy
      intro a p
      choose k w using fun z => pruning_exists (f (t z)) (g _).1
      let l := Function.update k u a
      have r : ∀ z, Pruned (f (t z)) (l z) := by
        intro z
        by_cases e : z = u
        · subst z; simpa [l] using p
        · simpa [l,e] using w z
      have q : AllLeaves P (l u) := h _ (.game s r) u
      simpa [l] using q

def Everywhere (M : MachineRule Q A) (S : Text Q A → Prop) (i : Bool) (v : Call J X Q A) :=
  ∀ a, Pruned v a → AllLeaves (Original M) a ∧ ∀ j, Possible (legalBit S) a j → j = i

theorem pruning_forces [Nonempty X] (M : MachineRule Q A) (S : Text Q A → Prop)
    (i : Bool) (v : Call J X Q A) (g : FullCall v) (h : Everywhere M S i v) :
    must M S i v := by
  refine ⟨(pruning_all v g _).mpr (fun a p => (h a p).1),fun j k => ?_⟩
  obtain ⟨a,p,y⟩ := prune_may _ _ _ k
  exact (h a p).2 _ y

end SerialProof
end Index
