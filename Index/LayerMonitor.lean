module
public import Index.GreenLayers
@[expose] public section
namespace Index

variable {Q I X : Type}

abbrev Notices (I : Type) := I → Bool × Bool
def RabinHit (e : ℕ → Notices I) := ∃ j,
  ¬ Often (fun i => (e i j).1 = true) ∧ Often (fun i => (e i j).2 = true)

structure Monitor (Q : Type) where
  State : Type
  Name : Type
  states : Listing State
  names : Listing Name
  first : State
  update : Slice Q → State → State
  event : Slice Q → State → Notices Name

def pickSide (s : X × X) (b : Bool) : X := if b then s.2 else s.1

variable [Fintype Q]

def addLayer (st : Listing Q) (M : Monitor Q) : Monitor Q where
  State := Cohort Q × M.State × M.State
  Name := Option (Bool × M.Name)
  states := listPair (listPair (listBits st) (listBits st)) (listPair M.states M.states)
  names := listOption (listPair listBool M.names)
  first := ((fun _ => false,fun _ => false),M.first,M.first)
  update s x :=
    let v := moveGroup s x.1
    (v,M.update (subLayer s v false) x.2.1,M.update (subLayer s v true) x.2.2)
  event s x j := match j with
    | none => (lostGroup s x.1,greenGroup s x.1)
    | some (b,i) => M.event (subLayer s (moveGroup s x.1) b) (pickSide x.2 b) i

def emptyMonitor (Q : Type) : Monitor Q where
  State := Unit
  Name := Empty
  states := listUnit
  names := listEmpty
  first := ()
  update _ _ := ()
  event _ _ := Empty.elim

def layerMonitor (st : Listing Q) : ℕ → Monitor Q
  | 0 => emptyMonitor Q
  | n+1 => addLayer st (layerMonitor st n)

def Detects (M : Monitor Q) (w : ℕ → Slice Q) (v : ℕ → M.State) :=
  RabinHit (fun i => M.event (w i) (v i))

def Thin (w : ℕ → Slice Q) (n : ℕ) :=
  ∃ k, ∀ i ≥ k, (layerSet (w i).1).card ≤ n

def Tracks (M : Monitor Q) (n : ℕ) :=
  ∀ (w : ℕ → Slice Q) (v : ℕ → M.State), (∀ i, v (i+1) = M.update (w i) (v i)) →
    (Detects M w v → ThreadHit w) ∧ (Thin w n → ThreadHit w → Detects M w v)

theorem tracks_more (st : Listing Q) (M : Monitor Q) (n : ℕ) (ih : Tracks M n) :
    Tracks (addLayer st M) (n+1) := by
  intro w v run
  let u := fun i => (v i).1
  let z := fun b i => pickSide (v i).2 b
  have step : ∀ i, u (i+1) = moveGroup (w i) (u i) :=
    fun i => congrArg Prod.fst (run i)
  have sub : ∀ b i, z b (i+1) = M.update (childWord w u b i) (z b i) := by
    intro b i
    unfold z childWord
    rw [step i,run i]
    cases b <;> rfl
  have hits : Detects (addLayer st M) w v ↔
      StableGreen w u ∨ ∃ b, Detects M (childWord w u b) (z b) := by
    have key : ∀ b j i, (addLayer st M).event (w i) (v i) (some (b,j)) =
        M.event (childWord w u b i) (z b i) j := by
      intro b j i
      unfold childWord
      rw [step]
      rfl
    constructor
    · rintro ⟨(_|⟨b,j⟩),a⟩
      · exact Or.inl a
      · right
        refine ⟨b,j,?_⟩
        simpa only [key] using a
    · rintro (a|⟨b,j,a⟩)
      · exact ⟨none,a⟩
      · exact ⟨some (b,j),by simpa only [key] using a⟩
  rw [hits]
  constructor
  · rintro (a|⟨b,e⟩)
    · exact green_hit step a
    · exact lift_child_hit step b ((ih _ _ (sub b)).1 e)
  · rintro ⟨k,thin⟩ h
    obtain ⟨fin,a|⟨b,c⟩⟩ := split_hit step h
    · exact Or.inl a
    obtain ⟨j,no⟩ := no_often fin
    refine Or.inr ⟨b,(ih _ _ (sub b)).2 ⟨max k j,fun i r => ?_⟩ c⟩
    unfold childWord
    rw [step]
    have lt := sublayer_smaller (no i (by omega)) b
    have bd := thin i (by omega)
    omega

theorem tracks_layers (st : Listing Q) (n : ℕ) : Tracks (layerMonitor st n) n := by
  induction n with
  | zero =>
    intro w v _
    constructor
    · rintro ⟨j,_⟩
      exact (show Empty from j).elim
    · rintro ⟨k,thin⟩ ⟨f,j,path,_⟩
      have pos := Finset.card_pos.mpr (show (layerSet (w (max k j)).1).Nonempty from
        ⟨_,(layer_mem _ _).mpr (path _ (le_max_right _ _)).1⟩)
      have := thin _ (le_max_left k j)
      omega
  | succ n ih => exact tracks_more st _ _ ih

def fullMonitor (st : Listing Q) := layerMonitor st (Fintype.card Q)

theorem monitor_exact (st : Listing Q) (w : ℕ → Slice Q) (v : ℕ → (fullMonitor st).State)
    (run : ∀ i, v (i+1) = (fullMonitor st).update (w i) (v i)) :
    Detects (fullMonitor st) w v ↔ ThreadHit w := by
  have h := tracks_layers st (Fintype.card Q) w v run
  exact ⟨h.1,h.2 ⟨0,fun _ _ => Finset.card_le_univ _⟩⟩

end Index
