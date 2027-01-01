module
public import Index.Prune
@[expose] public section
namespace Index
variable {A I X : Type}

abbrev SlotLetter (I A : Type) := A × (I → Bool)

def slotNumber (l : Listing I) (i : I) :=
  letI := l.eq
  l.states.idxOf i

def slotWalk (f : X → Bool → X) : ℕ → X → X
  | 0,x => f x false
  | n+1,x => slotWalk f n (f x true)

def slotAddr (l : Listing I) (i : I) :=
  slotWalk (fun (u : Addr) d => d::u) (slotNumber l i)

def slotGraph (l : Listing I) (f : X → Bool → X) (a : X → SlotLetter I A) : Frame Unit A X where
  label x := (a x).1
  edge _ x y := ∃ i, (a x).2 i = true ∧ y = slotWalk f (slotNumber l i) x

def slotTree (l : Listing I) (t : Tree (SlotLetter I A)) :=
  slotGraph l (fun (u : Addr) d => d::u) t

theorem graph_slots (l : Listing I) (f : X → Bool → X) (a : X → SlotLetter I A) :
    Slots I (slotGraph l f a) :=
  ⟨fun x i => slotWalk f (slotNumber l i) x,fun _ _ ⟨i,_,e⟩ => ⟨i,e⟩⟩

theorem slot_fold (l : Listing I) (x : X) (f : X → Bool → X) (a : X → SlotLetter I A) :
    Bisim (slotTree l (a ∘ sprout x (fun _ => f))) (slotGraph l f a)
      (fun u y => y = sprout x (fun _ => f) u) := by
  let v := sprout x (fun _ => f)
  have step : ∀ n u, v (slotWalk (fun (w : Addr) d => d::w) n u) = slotWalk f n (v u) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun u => ih (true::u)
  constructor
  · rintro u _ rfl; rfl
  · rintro u _ rfl _ _ ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,(step _ _).symm⟩
  · rintro u _ rfl _ _ ⟨i,h,rfl⟩
    exact ⟨_,⟨i,h,rfl⟩,(step _ _).symm⟩

def cursorMove (l : Listing I) (f : X → I → X) (z : X × ℕ) (d : Bool) : X × ℕ :=
  if d then (z.1,z.2+1)
  else ((l.states[z.2]?.map (f z.1)).getD z.1,0)

theorem cursor_walk (l : Listing I) (f : X → I → X) (i : I) (x : X) :
    slotWalk (cursorMove l f) (slotNumber l i) (x,0) = (f x i,0) := by
  let _ := l.eq
  have eq : ∀ n m, slotWalk (cursorMove l f) n (x,m) =
      ((l.states[m+n]?.map (f x)).getD x,0) := by
    intro n
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih =>
      intro m
      rw [slotWalk,show cursorMove l f (x,m) true = (x,m+1) from rfl,ih]
      rw [show m+1+n = m+(n+1) by omega]
  rw [eq,Nat.zero_add]
  have atSlot : l.states[slotNumber l i]? = some i := List.getElem?_idxOf (l.all i)
  rw [atSlot]
  rfl

theorem model_tree (l : Listing I) (M : Frame Unit A X) (x : X) (bd : Slots I M) :
    ∃ (t : Tree (SlotLetter I A)) (R : Addr → X → Prop), Bisim (slotTree l t) M R ∧ R [] x := by
  classical
  obtain ⟨f,h⟩ := bd
  let a : X × ℕ → SlotLetter I A := fun z =>
    (M.label z.1,fun i => decide (M.edge () z.1 (f z.1 i)))
  let v := sprout (x,0) (fun _ => cursorMove l f)
  have step : ∀ i u y, v u = (y,0) → v (slotAddr l i u) = (f y i,0) := by
    intro i u y e
    have walk : ∀ n w, v (slotWalk (fun (z : Addr) d => d::z) n w) =
        slotWalk (cursorMove l f) n (v w) := by
      intro n
      induction n with
      | zero => exact fun _ => rfl
      | succ n ih => exact fun w => ih (true::w)
    rw [slotAddr,walk,e,cursor_walk]
  refine ⟨a ∘ v,fun u y => v u = (y,0),⟨?_,?_,?_⟩,rfl⟩
  · intro u y e
    change M.label (v u).1 = M.label y
    rw [e]
  · rintro u y e _ _ ⟨i,b,rfl⟩
    have z : M.edge () (v u).1 (f (v u).1 i) := of_decide_eq_true b
    rw [e] at z
    exact ⟨f y i,z,step i u y e⟩
  · intro u y e d z b
    obtain ⟨i,rfl⟩ := h y z b
    refine ⟨slotAddr l i u,⟨i,?_,rfl⟩,step i u y e⟩
    change decide (M.edge () (v u).1 (f (v u).1 i)) = true
    rw [e]
    exact decide_eq_true b

end Index
