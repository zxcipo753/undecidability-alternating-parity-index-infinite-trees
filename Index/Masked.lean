module
public import Index.FrameLanguages
@[expose] public section
namespace Index
variable {A B V : Type} {J : Band}

-- On an unfolding, the first bit records whether both children exist.
-- A single successor is duplicated. At a dead end both edges are masked.
def masked (t : Tree (Bool × B)) : Frame Unit B Addr where
  label u := (t u).2
  edge _ u v := (t u).1 = true ∧ ∃ d, v = d::u

def twins (b : Bool) (p q : Modal J A V) : Modal J A V :=
  .fork b (fun i => if i then q else p)

def unrollMu : {V : Type} → Mu J Unit B V → Modal J (Bool × B) V
  | _, .atom f => .test (fun a => f a.2)
  | _, .var v => .ref v
  | _, .conj p q => twins false (unrollMu p) (unrollMu q)
  | _, .disj p q => twins true (unrollMu p) (unrollMu q)
  | _, .dia _ p => twins false (.test Prod.fst) (.fork true fun d => .next d (unrollMu p))
  | _, .box _ p => twins true (.test fun a => !a.1) (.fork false fun d => .next d (unrollMu p))
  | _, .bind c p => .bind c (unrollMu p)

theorem unroll_free (p : Mu J Unit B V) (v : V) : uses (unrollMu p) v ↔ p.free v := by
  induction p <;> simp_all [unrollMu,twins,uses,Mu.free,Bool.exists_bool]

theorem unroll_number (p : Mu J Unit B V) (r : V → Color J) :
    numbered r (unrollMu p) ↔ p.ranked r := by
  induction p <;> simp_all [unrollMu,twins,numbered,Mu.ranked,unroll_free,Bool.forall_bool]

theorem twins_and (p q : Modal J A V) (t : Tree A) (e : Env V) (u : Addr) :
    meaning t (twins false p q) e u ↔ meaning t p e u ∧ meaning t q e u :=
  Bool.forall_bool (p := fun i => meaning t (if i then q else p) e u)

theorem twins_or (p q : Modal J A V) (t : Tree A) (e : Env V) (u : Addr) :
    meaning t (twins true p q) e u ↔ meaning t p e u ∨ meaning t q e u :=
  Bool.exists_bool (p := fun i => meaning t (if i then q else p) e u)

theorem unroll_exact (p : Mu J Unit B V) (t : Tree (Bool × B)) (e : Env V) :
    meaning t (unrollMu p) e = interp (masked t) p e := by
  induction p with
  | atom | var => rfl
  | bind c p i =>
    change fixed (EvenP (color J c)) (bindBody (meaning t (unrollMu p)) e) =
      fixed _ (bindBody (interp (masked t) p) e)
    exact bind_congr _ (fun w => i (extendEnv e w))
  | conj p q i j =>
    funext u
    apply propext
    rw [unrollMu,twins_and,i,j]
    rfl
  | disj p q i j =>
    funext u
    apply propext
    rw [unrollMu,twins_or,i,j]
    rfl
  | dia d p i =>
    funext u
    apply propext
    rw [unrollMu,twins_and]
    change ((t u).1 = true ∧ ∃ d, meaning t (unrollMu p) e (d::u)) ↔
      ∃ v, ((t u).1 = true ∧ ∃ d, v = d::u) ∧ interp (masked t) p e v
    rw [i]
    exact ⟨fun ⟨h,d,n⟩ => ⟨_,⟨h,d,rfl⟩,n⟩,by rintro ⟨_,⟨h,d,rfl⟩,n⟩; exact ⟨h,d,n⟩⟩
  | box d p i =>
    funext u
    apply propext
    rw [unrollMu,twins_or]
    change ((!(t u).1) = true ∨ ∀ d, meaning t (unrollMu p) e (d::u)) ↔
      ∀ v, ((t u).1 = true ∧ ∃ d, v = d::u) → interp (masked t) p e v
    rw [i]
    constructor
    · rintro h _ ⟨m,d,rfl⟩
      exact h.resolve_left (by simp [m]) d
    · intro h
      cases m : (t u).1
      · exact Or.inl rfl
      · exact Or.inr (fun d => h _ ⟨m,d,rfl⟩)

end Index
