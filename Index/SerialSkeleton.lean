module
public import Index.MixedFormula
public import Index.SerialNumbers
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

abbrev Channels := Bool ⊕ Option (Bool × Bool)
abbrev Notice (J : Band) := Letter (up J) × (Channels → Prop)

def rises (u v : Notice J) := u.1 = v.1 ∧ ∀ i, u.2 i → v.2 i

def flagsOf (u : Notice J) : Flags :=
  ⟨u.2 (.inr none),fun i => u.2 (.inr (some (false,i))),fun i => u.2 (.inr (some (true,i)))⟩

def above (u : Notice J) := u.1.1 = false → u.2 (.inl false)
def peakAt (u : Notice J) := u.1.1 = false ∧ u.2 (.inl true)

def announced (e : Edges X) (l : X → Notice J) (x : X) (a : Pair J false) (c : Pair J true) :=
  (∀ t, Resolution e x t → ∀ u, above (l (t u))) ∧
    ((∃ t, Resolution e x t ∧ ∃ u, peakAt (l (t u))) ∨
      playTests e x (Prod.fst ∘ l) (flagsOf ∘ l) a c)

theorem linear_some (J : Band) (P : A → Prop) : LinearDirections (somewhere J P) := by
  intro _ _ U h
  exact ⟨fun _ => ((),sink J false),h.imp_right (fun ⟨i,r⟩ => ⟨i,r,rfl⟩)⟩

theorem linear_all (J : Band) (P : A → Prop) : LinearDirections (dualTest (everywhere J P)) := by
  intro _ _ U h
  exact ⟨fun _ => ((),sink J true),fun v => h ⟨v.1,fun i t => v.2 i ⟨t,rfl⟩⟩⟩

theorem notice_test [Fintype Q] (B : Test J (Notice J) Q) (q : Q) (m : Bool)
    (p : OrderedTest rises B) :
    ∃ t : Mu J Bool (Notice J) Empty, Ready Empty.elim rises t ∧
      ∀ (X : Type) (M : Frame Bool (Notice J) X) x,
        interp M t Empty.elim x ↔ Win (choiceGame m M.edge M.label B) true (x,q) := by
  obtain ⟨t,n,u,e⟩ := mixed_formula B q (fun _ => m) (R := rises)
    (fun _ => ⟨rfl,fun _ => id⟩)
    (fun _ _ _ h k => ⟨h.1.trans k.1,fun i v => k.2 i (h.2 i v)⟩) p
  exact ⟨_,⟨n,u⟩,e⟩

def withQueries (B : Test J (Input J) Q) : Test J (Notice J) Q :=
  pull B (fun u => (u.1,flagsOf u))

theorem ordered_queries {B : Test J (Input J) Q} (p : Queries B) :
    OrderedTest rises (withQueries B) := by
  rintro q ⟨a,u⟩ ⟨b,v⟩ ⟨h,m⟩ P
  change a = b at h
  subst b
  exact p _ _ _ _ _ ⟨m _,fun _ => m _,fun _ => m _⟩

theorem skeleton_formula (a : Pair J false) (c : Pair J true) :
    ∃ t : Mu J Bool (Notice J) Empty, Ready Empty.elim rises t ∧
      ∀ (X : Type) (M : Frame Bool (Notice J) X), serial M → ∀ x,
        interp M t Empty.elim x ↔ announced M.edge M.label x a c := by
  obtain ⟨l,nl,el⟩ := notice_test (everywhere J above) () false
    (fun _ _ _ h _ w => ⟨fun z => h.2 _ (w.1 ((congrArg Prod.fst h.1).trans z)),w.2⟩)
  obtain ⟨u,nu,eu⟩ := notice_test (somewhere J peakAt) () true
    (fun _ _ _ h _ => Or.imp (fun p => ⟨(congrArg Prod.fst h.1).symm.trans p.1,h.2 _ p.2⟩) id)
  obtain ⟨g,ng,eg⟩ := notice_test _ none false (ordered_queries (guard_positive c))
  obtain ⟨f,nf,ef⟩ := notice_test _ none true (ordered_queries (forecast_positive a))
  refine ⟨.conj l (.disj u (.conj g f)),⟨⟨nl.1,nu.1,ng.1,nf.1⟩,nl.2,nu.2,ng.2,nf.2⟩,?_⟩
  intro X M m x
  change (interp M l Empty.elim x ∧ (interp M u Empty.elim x ∨
    (interp M g Empty.elim x ∧ interp M f Empty.elim x))) ↔ _
  rw [el,eu,eg,ef,all_choices m (linear_all _ _),choices_exact m (linear_some _ _)]
  simp only [all_exact,some_exact]
  rfl

def message (g : Letter (up J)) (l u : Prop) (r : Flags) : Notice J :=
  (g,fun z => match z with
    | .inl false => l
    | .inl true => u
    | .inr none => r.C
    | .inr (some (false,i)) => r.H i
    | .inr (some (true,i)) => r.R i)

variable {K' : Bool → Band} {T : Bool → Type}

theorem decoder_formula (width : 3 ≤ J.width) (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (K' i) A (T i)) (q : ∀ i, T i) (b : ∀ i, Mode (K' i) (T i)) :
    ∃ p : Mu J Bool (Notice J) Empty, Ready Empty.elim rises p ∧
      ∀ (X : Type) (e : Edges X) (_ : FullEdges e) (x : X)
        (Y : ∀ y, Bool → (SidePoint e y → A) → Prop),
        (∀ y, Covers (sides U r a B q e y).base (forced B q b e y) (Y y)) →
        ∀ (g : X → Letter (up J)) (s : ∀ y, SignalsAt (SidePoint e y) A (Tape A K' T)),
          let D := sides U r a B q e
          let l := fun y => message (g y) (aboveBottom (D y) (s y)) (atTop (D y) (s y))
            (graphFlags (D y) (Y y) (s y))
          interp (⟨l,slotEdges e⟩ : Frame Bool (Notice J) X) p Empty.elim x ↔
            SerialTotal (slotEdges e) x g (fun y => graphDecode (D y) (s y)) := by
  obtain ⟨d,h⟩ := adjacent_pair width false
  obtain ⟨c,k⟩ := adjacent_pair width true
  obtain ⟨p,n,t⟩ := skeleton_formula d c
  refine ⟨p,n,fun X e m x Y cov g s => ?_⟩
  intro D l
  exact (t X ⟨l,slotEdges e⟩ (slot_edges_total m) x).trans (serial_transfer U r a B q b m x Y cov g s h k).symm

end SerialProof
end Index
