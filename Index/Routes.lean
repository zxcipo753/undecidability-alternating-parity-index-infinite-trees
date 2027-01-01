module
public import Index.Game

@[expose] public section
namespace Index
variable {X : Type} {E : X → Val X} {x y z : X} {c d : ℕ}

def Route (E : X → Val X) (x : X) (c : ℕ) (y : X) :=
  ∃ (n : ℕ) (p : ℕ → X) (v : ℕ → ℕ), 0 < n ∧ p 0 = x ∧ p n = y ∧
    (∀ i < n, E (p i) (v i) (p (i+1)) ∧ v i ≤ c) ∧ ∃ i < n, v i = c

theorem one (e : E x c y) : Route E x c y := by
  refine ⟨1,(fun i => if i = 0 then x else y),fun _ => c,by decide,rfl,rfl,?_,0,by decide,rfl⟩
  intro i h
  obtain rfl : i = 0 := by omega
  exact ⟨e,le_rfl⟩

theorem prepend (e : E x d y) (r : Route E y c z) (le : d ≤ c) : Route E x c z := by
  obtain ⟨n,p,v,h,rfl,rfl,step,i,l,hi⟩ := r
  refine ⟨n+1,(fun j => Nat.casesOn j x p),(fun j => Nat.casesOn j d v),by omega,rfl,rfl,?_,i+1,by omega,hi⟩
  rintro (_|j) hj
  · exact ⟨e,le⟩
  · exact step j (by omega)

theorem block_index (n : ℕ → ℕ) (hn : ∀ i, 0 < n i) :
    ∃ (a f : ℕ → ℕ), a 0 = 0 ∧ (∀ i, a (i+1) = a i + n i) ∧
      (∀ i, i ≤ a i) ∧ (∀ t, a (f t) ≤ t ∧ t < a (f t) + n (f t)) ∧
      ∀ i j, j < n i → f (a i+j) = i := by
  let a : ℕ → ℕ := Nat.rec 0 (fun i p => p + n i)
  have grow : StrictMono a := strictMono_nat_of_lt_succ (fun i => Nat.lt_add_of_pos_right (hn i))
  have cov : ∀ t, ∃ i, a i ≤ t ∧ t < a (i+1) := by
    intro t
    induction t with
    | zero => exact ⟨0,le_rfl,grow (Nat.zero_lt_one)⟩
    | succ t ih =>
      obtain ⟨i,h,r⟩ := ih
      by_cases u : t+1 < a (i+1)
      · exact ⟨i,by omega,u⟩
      · exact ⟨i+1,by omega,lt_of_eq_of_lt (by omega : t+1 = a (i+1)) (grow (Nat.lt_succ_self (i+1)))⟩
  choose f hf using cov
  refine ⟨a,f,rfl,fun _ => rfl,fun i => grow.id_le i,hf,?_⟩
  intro i j h
  have l := hf (a i+j)
  have r : a i+j < a (i+1) := Nat.add_lt_add_left h _
  have h₁ : f (a i+j) < i+1 := grow.lt_iff_lt.mp (lt_of_le_of_lt l.1 r)
  have h₂ : i < f (a i+j)+1 := grow.lt_iff_lt.mp (lt_of_le_of_lt (Nat.le_add_right _ _) l.2)
  omega

theorem route_parity {b : Bool}
    (win : ∀ (p : ℕ → X) (c : ℕ → ℕ), (∀ i, E (p i) (c i) (p (i+1))) → Good b c)
    (p : ℕ → X) (c : ℕ → ℕ) (path : ∀ i, Route E (p i) (c i) (p (i+1))) : Good b c := by
  unfold Route at path
  choose n u v hn start last steps hit using path
  obtain ⟨a,f,_,next,ge,hf,inv⟩ := block_index n hn
  let w := fun t => v (f t) (t-a (f t))
  let z := fun t => u (f t) (t-a (f t))
  have wz : ∀ i j, j < n i → w (a i+j) = v i j ∧ z (a i+j) = u i j := by
    intro i j l
    simp [w,z,inv i j l]
  have endpt : ∀ i j, j ≤ n i → z (a i+j) = u i j := by
    intro i j h
    rcases h.eq_or_lt with rfl|l
    · rw [← next,last,← start (i+1)]
      exact (wz (i+1) 0 (hn _)).2
    · exact (wz i j l).2
  have full : ∀ t, E (z t) (w t) (z (t+1)) ∧ w t ≤ c (f t) := by
    intro t
    have h := hf t
    have l : t-a (f t) < n (f t) := by omega
    have e := endpt (f t) (t-a (f t)+1) l
    rw [← Nat.add_assoc,Nat.add_sub_of_le h.1] at e
    rw [e]
    exact steps (f t) _ l
  obtain ⟨k,⟨⟨m,bd⟩,many⟩,par⟩ := win z w (fun t => (full t).1)
  have limit : ∀ i ≥ m, c i ≤ k := by
    intro i hi
    obtain ⟨j,l,r⟩ := hit i
    have e := bd (a i+j) (by have := ge i; omega)
    rwa [(wz i j l).1,r] at e
  refine ⟨k,⟨⟨m,limit⟩,?_⟩,par⟩
  intro i
  obtain ⟨t,ht,r⟩ := many (a (max i m))
  have g : StrictMono a := strictMono_nat_of_lt_succ (by
    intro j; rw [next]; exact Nat.lt_add_of_pos_right (hn j))
  have l := (hf t).2
  rw [← next] at l
  have j : max i m < f t+1 := g.lt_iff_lt.mp (lt_of_le_of_lt ht l)
  exact ⟨f t,by omega,le_antisymm (limit _ (by omega)) (r ▸ (full t).2)⟩

theorem shift_good {b : Bool} {c : ℕ → ℕ} (h : Good b c) :
    Good (!b) (fun i => c i + 1) := by
  obtain ⟨k,⟨⟨m,d⟩,r⟩,rfl⟩ := h
  refine ⟨k+1,⟨⟨m,fun i l => Nat.succ_le_succ (d i l)⟩,?_⟩,parity_succ k⟩
  intro n
  obtain ⟨i,l,e⟩ := r n
  exact ⟨i,l,congrArg Nat.succ e⟩

end Index
