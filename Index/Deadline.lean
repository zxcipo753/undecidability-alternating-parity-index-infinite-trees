module
public import Index.Tape
@[expose] public section
namespace Index
variable {Q G : Type}

-- A tight space budget makes the condition backward closed: a predecessor
-- has one more unit of time and its head is at most one cell farther right.
def Timed (M : MachineRule Q G) (H : ℕ) : ℕ → Config Q G → Prop
  | 0, _ => False
  | n+1, c => c.head < H+(n+1) ∧ ∀ d, stepConfig M c = some d → Timed M H n d

theorem timed_space {M : MachineRule Q G} {H n : ℕ} {c : Config Q G}
    (h : Timed M H n c) : c.head < H+n := by
  cases n with
  | zero => exact False.elim h
  | succ => exact h.1

theorem step_space {M : MachineRule Q G} {c d : Config Q G} (h : stepConfig M c = some d) :
    c.head ≤ d.head+1 ∧ d.head ≤ c.head+1 := by
  unfold stepConfig at h
  obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp h
  change c.head ≤ moveHead c.head z.2.2 + 1 ∧ moveHead c.head z.2.2 ≤ c.head+1
  rcases z.2.2 with _|(_|_) <;> simp [moveHead] <;> omega

theorem initial_timed (M : MachineRule Q G) (H : ℕ) (stop : computation M H = none) :
    Timed M H H (initialConfig M) := by
  suffices ∀ n i, i+n = H → ∀ c, computation M i = some c → c.head ≤ i → Timed M H n c from
    this H 0 (Nat.zero_add _) _ rfl le_rfl
  intro n
  induction n with
  | zero =>
    intro i e c h _
    rw [Nat.add_zero] at e
    rw [e,stop] at h
    contradiction
  | succ n ih =>
    intro i e c h b
    refine ⟨by omega, fun d k => ih (i+1) (by omega) d ?_ ?_⟩
    · change (computation M i).bind (stepConfig M) = _
      rw [h]
      exact k
    · have := step_space k
      omega

def splice (c : Config Q G) (w : ℕ) (tail : ℕ → G) : Config Q G :=
  {c with tape := fun i => if i < w then c.tape i else tail i}

theorem splice_step {M : MachineRule Q G} {c d : Config Q G} (h : stepConfig M c = some d)
    {w : ℕ} (b : c.head < w) (tail : ℕ → G) :
    stepConfig M (splice c w tail) = some (splice d w tail) := by
  unfold stepConfig at h ⊢
  obtain ⟨z,e,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [splice,ite_eq_left b,e,Option.map_some,Option.some.injEq,Config.mk.injEq,
    true_and]
  funext i
  by_cases p : i = c.head
  · simp [p,b]
  · simp [p]

-- Only a bounded prefix of the tape is stored. Complete it existentially
-- to an infinite tape. All genuine edges commute with this completion.
def Within (M : MachineRule Q G) (H : ℕ) (c : Config Q G) (l i : ℕ) :=
  ∃ tail, Timed M H (H-i) (splice c (min l (H+H)) tail)

theorem within_space {M : MachineRule Q G} {H l i : ℕ} {c : Config Q G}
    (h : Within M H c l i) : c.head < H+H ∧ i < H := by
  obtain ⟨u,e⟩ := h
  have m := timed_space e
  change c.head < H+(H-i) at m
  have : H-i ≠ 0 := by
    intro w
    rw [w] at e
    exact e
  omega

theorem within_step {M : MachineRule Q G} {H l i : ℕ} {c d : Config Q G}
    (h : stepConfig M c = some d) (b : c.head < l) :
    Within M H c l i ↔ Within M H d l (i+1) := by
  constructor
  · intro a
    obtain ⟨s,t⟩ := within_space a
    obtain ⟨u,e⟩ := a
    rw [show H-i = (H-(i+1))+1 by omega] at e
    exact ⟨u,e.2 _ (splice_step h (lt_min b s) u)⟩
  · intro a
    obtain ⟨_,t⟩ := within_space a
    obtain ⟨u,e⟩ := a
    have s := timed_space e
    change d.head < H+(H-(i+1)) at s
    have z := step_space h
    refine ⟨u,?_⟩
    rw [show H-i = (H-(i+1))+1 by omega]
    refine ⟨show c.head < H+(H-(i+1)+1) by omega,?_⟩
    intro y p
    rw [splice_step h (show c.head < min l (H+H) by omega) u] at p
    exact Option.some.inj p ▸ e

theorem within_start (M : MachineRule Q G) (H : ℕ) (stop : computation M H = none) (l : ℕ) :
    Within M H (initialConfig M) l 0 := by
  refine ⟨fun _ => M.zero,?_⟩
  have a : splice (initialConfig M) (min l (H+H)) (fun _ => M.zero) = initialConfig M := by
    simp [splice,initialConfig]
  rw [a,Nat.sub_zero]
  exact initial_timed M H stop

end Index
