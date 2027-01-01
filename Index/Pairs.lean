module
public import Index.Vertices
@[expose] public section
namespace Index
open scoped Classical
variable {Q G : Type}

abbrev Twin (Q G : Type) := Glyph Q G × Glyph Q G
def copyCell (Q : Type) (x : G) : Twin Q G := (plainCell Q x,plainCell Q x)

def pairCell (q r : Q) (a b : G) (h k : ℕ) (t : ℕ → G) (i : ℕ) : Twin Q G :=
  (.inl (if i = h then a else t i, if i = h then some q else none),
   .inl (if i = h then b else t i, if i = k then some r else none))

def pairWord (q r : Q) (a b : G) (h k l : ℕ) (t : ℕ → G) :=
  (List.range l).map (pairCell q r a b h k t)

theorem stationary (q r : Q) (a b : G) (h l : ℕ) (t : ℕ → G) (p : h < l) :
    pairWord q r a b h h l t = segment (copyCell Q) t 0 h ++ [(headCell q a,headCell r b)] ++
      segment (copyCell Q) t (h+1) (l-(h+1)) := by
  unfold pairWord
  rw [surround _ (copyCell Q) t h 1 l p]
  · simp [List.range_succ,pairCell,headCell]
  · intro i e; simp [pairCell,copyCell,plainCell,e.ne]
  · intro i e; simp [pairCell,copyCell,plainCell,show i ≠ h by omega]

theorem build_stay (q r : Q) (a b : G) (free : Bool) :
    Builds (fun P => ∃ h l t, h < l ∧ (free = true ∨ h = 0) ∧ P (pairWord q r a b h h l t)) := by
  apply build_eq (build_sides a (copyCell Q) 1 [(headCell q a,headCell r b)] free)
  intro P
  constructor
  · rintro ⟨n,m,t,p,h⟩
    refine ⟨n,n+1+m,t,by omega,p,?_⟩
    rw [stationary _ _ _ _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    exact h
  · rintro ⟨n,l,t,p,e,h⟩
    rw [stationary _ _ _ _ _ _ _ p] at h
    exact ⟨n,_,t,e,h⟩

def nearHead (d : Bool) (n : ℕ) := if d then n else n+1
def movingPair (q r : Q) (a b x : G) (d : Bool) : List (Twin Q G) :=
  let old := (headCell q a,plainCell Q b)
  let new := (plainCell Q x,headCell r x)
  if d then [old,new] else [new,old]

theorem moving (q r : Q) (a b : G) (d : Bool) (n l : ℕ) (t : ℕ → G) (p : n+2 ≤ l) :
    pairWord q r a b (nearHead d n) (nearHead (!d) n) l t =
      segment (copyCell Q) t 0 n ++ movingPair q r a b (t (nearHead (!d) n)) d ++
      segment (copyCell Q) t (n+2) (l-(n+2)) := by
  unfold pairWord
  rw [surround _ (copyCell Q) t n 2 l p]
  · cases d <;> simp [show List.range 2 = [0,1] by rfl,pairCell,nearHead,movingPair,
      headCell,plainCell]
  · intro i e
    have u : i ≠ nearHead d n := by unfold nearHead; split <;> omega
    have v : i ≠ nearHead (!d) n := by unfold nearHead; split <;> omega
    simp [pairCell,u,v,copyCell,plainCell]
  · intro i e
    have u : i ≠ nearHead d n := by unfold nearHead; split <;> omega
    have v : i ≠ nearHead (!d) n := by unfold nearHead; split <;> omega
    simp [pairCell,u,v,copyCell,plainCell]

theorem build_move [Fintype G] (q r : Q) (a b : G) (d : Bool) :
    Builds (fun P => ∃ n l t, n+2 ≤ l ∧
      P (pairWord q r a b (nearHead d n) (nearHead (!d) n) l t)) := by
  apply build_eq (build_union (fun x => build_sides a (copyCell Q) 2 (movingPair q r a b x d) true))
  intro P
  constructor
  · rintro ⟨x,n,m,t,_,e⟩
    let k := nearHead (!d) n
    have z : k = n ∨ k = n+1 := by simp only [k,nearHead]; split <;> simp
    let s := fun i => if i = k then x else t i
    have l : segment (copyCell Q) s 0 n = segment (copyCell Q) t 0 n := by
      apply List.map_congr_left
      intro i b
      have := List.mem_range.mp b
      simp [s,show i ≠ k by omega]
    have h : segment (copyCell Q) s (n+2) m = segment (copyCell Q) t (n+2) m := by
      apply List.map_congr_left
      intro i _
      simp [s,show n+2+i ≠ k by omega]
    refine ⟨n,n+2+m,s,by omega,?_⟩
    rw [moving _ _ _ _ _ _ _ _ (by omega),Nat.add_sub_cancel_left,l,h,
      show s (nearHead (!d) n) = x by simp [s,k]]
    exact e
  · rintro ⟨n,l,t,p,h⟩
    rw [moving _ _ _ _ _ _ _ _ p] at h
    exact ⟨_,n,_,t,Or.inl rfl,h⟩

theorem build_displacement [Fintype G] (q r : Q) (a b : G) (d : Option Bool) :
    Builds (fun P => ∃ h l t, h < l ∧ moveHead h d < l ∧
      P (pairWord q r a b h (moveHead h d) l t)) := by
  rcases d with _|(_|_)
  · apply build_eq (build_stay q r a b true)
    intro P
    simp [moveHead]
  · apply build_eq (build_or (build_stay q r a b false) (build_move q r a b false))
    intro P
    constructor
    · rintro (⟨h,l,t,u,e,z⟩|⟨n,l,t,u,z⟩)
      · obtain rfl : h = 0 := by simpa using e
        exact ⟨0,l,t,u,u,z⟩
      · exact ⟨n+1,l,t,u,show n < l by omega,z⟩
    · rintro ⟨_|n,l,t,h,_,e⟩
      · exact Or.inl ⟨0,l,t,h,Or.inr rfl,e⟩
      · exact Or.inr ⟨n,l,t,h,e⟩
  · apply build_eq (build_move q r a b true)
    intro P
    exact ⟨fun ⟨n,l,t,h,e⟩ => ⟨n,l,t,by omega,h,e⟩,fun ⟨n,l,t,_,h,e⟩ => ⟨n,l,t,h,e⟩⟩

theorem zip_cells (c d : Config Q G) (l : ℕ) :
    (cellWord c l).zip (cellWord d l) =
      (List.range l).map (fun i => (.inl (cellAt c i),.inl (cellAt d i))) := by
  apply List.ext_getElem (by simp [cellWord])
  intro i _ _
  simp [cellWord]

theorem build_run_cells [Fintype Q] [Fintype G] (M : MachineRule Q G) :
    Builds (fun P => ∃ c d l, stepConfig M c = some d ∧ c.head < l ∧ d.head < l ∧
      P ((cellWord c l).zip (cellWord d l))) := by
  apply build_eq (build_union (fun q => build_union (fun a =>
    build_union (fun z : Q × G × Option Bool => build_when (M.rule q a = some z)
      (build_displacement q z.1 a z.2.1 z.2.2)))))
  intro P
  constructor
  · rintro ⟨q,a,⟨r,b,w⟩,rule,h,l,t,u,v,e⟩
    let c : Config Q G := ⟨q,h,fun i => if i = h then a else t i⟩
    let d : Config Q G := ⟨r,moveHead h w,fun i => if i = h then b else t i⟩
    refine ⟨c,d,l,?_,u,v,?_⟩
    · simp [stepConfig,c,rule,d]
      funext i
      split <;> simp_all
    · rw [zip_cells]
      exact e
  · rintro ⟨c,d,l,step,u,v,e⟩
    unfold stepConfig at step
    obtain ⟨z,rule,rfl⟩ := Option.map_eq_some_iff.mp step
    refine ⟨c.control,c.tape c.head,z,rule,c.head,l,c.tape,u,v,?_⟩
    rw [zip_cells] at e
    unfold pairWord
    convert e using 2
    funext i
    by_cases h : i = c.head <;> simp [pairCell,cellAt,h]

end Index
