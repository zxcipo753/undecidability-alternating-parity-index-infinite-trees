module
public import Index.LayerMonitor
@[expose] public section
namespace Index

variable {I : Type} [Fintype I]

theorem often_some {P : ℕ → I → Prop} (r : Often (fun n => ∃ i, P n i)) :
    ∃ i, Often (fun n => P n i) := by
  by_contra no
  have h : ∀ i, ∃ n, ∀ m ≥ n, ¬ P m i := fun i => no_often (fun w => no ⟨i,w⟩)
  choose a e using h
  obtain ⟨m,l,i,b⟩ := r (Finset.univ.sup a)
  exact e i m ((Finset.le_sup (f := a) (Finset.mem_univ i)).trans l) b

-- An entry (i,j) records that j was reset more recently than i.
-- Simultaneous resets may tie.
abbrev Recent (I : Type) := I × I → Bool

def updateRecent (r : Recent I) (e : Notices I) : Recent I :=
  fun z => !(e z.1).1 && ((e z.2).1 || r z)

def newerSet (r : Recent I) (i : I) := layerSet (fun j => r (i,j))

def scoreEvent (r : Recent I) (e : Notices I) (i : I) :=
  if (e i).1 then 2 * (newerSet r i).card + 2
  else if (e i).2 then 2 * (newerSet r i).card + 1 else 0

def emitRank (r : Recent I) (e : Notices I) := Finset.univ.sup (scoreEvent r e)

theorem rank_cap (r : Recent I) (e : Notices I) :
    emitRank r e ≤ 2 * Fintype.card I + 2 := by
  apply Finset.sup_le
  intro i _
  have := Finset.card_le_univ (newerSet r i)
  unfold scoreEvent
  split_ifs <;> omega

theorem emitted (r : Recent I) (e : Notices I) (i : I) :
    scoreEvent r e i ≤ emitRank r e := Finset.le_sup (Finset.mem_univ i)

theorem rank_source {r : Recent I} {e : Notices I} (p : 0 < emitRank r e) :
    ∃ i, emitRank r e = scoreEvent r e i := by
  have ne : (Finset.univ : Finset I).Nonempty := by
    by_contra a
    have : emitRank r e ≤ 0 := Finset.sup_le (fun i m => (a ⟨i,m⟩).elim)
    omega
  obtain ⟨i,_,v⟩ := Finset.exists_mem_eq_sup _ ne (scoreEvent r e)
  exact ⟨i,v⟩

variable {r : ℕ → Recent I} {e : ℕ → Notices I}

theorem rank_grows (step : ∀ n, r (n+1) = updateRecent (r n) (e n))
    (i : I) {n m : ℕ} (le : n ≤ m)
    (keep : ∀ k, n ≤ k → k < m → (e k i).1 ≠ true) :
    (newerSet (r n) i).card ≤ (newerSet (r m) i).card := by
  apply Finset.card_le_card
  intro j a
  rw [newerSet,layer_mem] at a ⊢
  induction m,le using Nat.le_induction with
  | base => exact a
  | succ m l ih =>
    have x := ih (fun k b c => keep k b (by omega))
    simp [step m,updateRecent,x,keep m l (by omega)]

theorem older_outweighs (step : ∀ n, r (n+1) = updateRecent (r n) (e n))
    (i j : I) {a m : ℕ} (lt : a < m)
    (keep : ∀ n ≥ a, (e n i).1 ≠ true) (reset : (e a j).1 = true) :
    (newerSet (r m) j).card < (newerSet (r m) i).card := by
  have inv : ∀ n ≥ a+1, r n (i,j) = true ∧ r n (j,j) = false ∧
      ∀ k, r n (j,k) = true → r n (i,k) = true := by
    intro n l
    induction n,l using Nat.le_induction with
    | base => simp [step a,updateRecent,reset,keep a le_rfl]
    | succ n l ih =>
      have u := keep n (by omega)
      rw [step]
      refine ⟨by simp [updateRecent,u,ih.1],by simp [updateRecent,ih.2.1],?_⟩
      intro k h
      simp only [updateRecent,Bool.and_eq_true,Bool.or_eq_true] at h
      simp only [updateRecent,Bool.and_eq_true,Bool.or_eq_true]
      exact ⟨by simpa using u,h.2.imp_right (ih.2.2 k)⟩
  obtain ⟨v,w,h⟩ := inv m lt
  apply Finset.card_lt_card
  constructor
  · exact fun k t => (layer_mem (fun z => r m (i,z)) k).mpr
      (h k ((layer_mem (fun z => r m (j,z)) k).mp t))
  · intro t
    have bad : r m (j,j) = true := (layer_mem (fun z => r m (j,z)) j).mp
      (t ((layer_mem (fun z => r m (i,z)) j).mpr v))
    exact Bool.false_ne_true (w.symm.trans bad)

theorem odd_emission (step : ∀ n, r (n+1) = updateRecent (r n) (e n))
    (bad : Good false (fun n => emitRank (r n) (e n))) : RabinHit e := by
  obtain ⟨k,⟨⟨n,cap⟩,hit⟩,odd⟩ := bad
  have parity : k % 2 ≠ 0 := by simpa [EvenP] using odd
  have many : Often (fun m => ∃ i, scoreEvent (r m) (e m) i = k) := by
    intro a
    obtain ⟨m,l,b⟩ := hit a
    have pos : 0 < emitRank (r m) (e m) := by change emitRank _ _ = k at b; omega
    obtain ⟨i,t⟩ := rank_source pos
    exact ⟨m,l,i,t.symm.trans b⟩
  obtain ⟨i,inf⟩ := often_some many
  have info : ∀ m, scoreEvent (r m) (e m) i = k →
      (e m i).2 = true ∧ 2 * (newerSet (r m) i).card + 1 = k := by
    intro m h
    unfold scoreEvent at h
    split_ifs at h with a b
    · omega
    · exact ⟨b,h⟩
    · omega
  refine ⟨i,?_,fun j => ?_⟩
  · intro again
    obtain ⟨a,l,h⟩ := inf n
    have val := (info a h).2
    obtain ⟨m,le,d⟩ := again a
    have next : ∃ m ≥ a, (e m i).1 = true := ⟨m,le,d⟩
    let t := Nat.find next
    have lo : a ≤ t := (Nat.find_spec next).1
    have grow := rank_grows step i lo (fun j g b h' => Nat.find_min next b ⟨g,h'⟩)
    have maxed := (emitted (r t) (e t) i).trans (cap t (by omega))
    have z : (e t i).1 = true := (Nat.find_spec next).2
    rw [scoreEvent,ite_eq_left z] at maxed
    omega
  · obtain ⟨m,l,h⟩ := inf j
    exact ⟨m,l,(info m h).1⟩

theorem even_emission (step : ∀ n, r (n+1) = updateRecent (r n) (e n))
    (good : Good true (fun n => emitRank (r n) (e n))) : ¬ RabinHit e := by
  rintro ⟨i,freq,inf⟩
  obtain ⟨n,keep⟩ := no_often freq
  obtain ⟨k,⟨⟨b,cap⟩,hit⟩,even⟩ := good
  have parity : k % 2 = 0 := by simpa [EvenP] using even
  have bound : ∀ m ≥ n, 2 * (newerSet (r m) i).card + 1 ≤ k := by
    intro m l
    obtain ⟨j,s,g⟩ := inf (max b m)
    have grow := rank_grows step i (show m ≤ j by omega) (fun a u _ => keep a (by omega))
    have h := (emitted (r j) (e j) i).trans (cap j (by omega))
    rw [scoreEvent,ite_eq_right (keep j (by omega)),ite_eq_left g] at h
    omega
  have pos : 0 < k := by have := bound n le_rfl; omega
  have many : Often (fun m => ∃ j, (e m j).1 = true ∧ 2 * (newerSet (r m) j).card + 2 = k) := by
    intro x
    obtain ⟨m,l,h⟩ := hit x
    change emitRank (r m) (e m) = k at h
    obtain ⟨j,t⟩ := rank_source (h.symm ▸ pos : 0 < emitRank (r m) (e m))
    rw [t,scoreEvent] at h
    split_ifs at h with d g
    · exact ⟨m,l,j,d,h⟩
    · omega
    · omega
  obtain ⟨j,o⟩ := often_some many
  obtain ⟨a,l,d,_⟩ := o n
  obtain ⟨m,t,_,v⟩ := o (a+1)
  have lt := older_outweighs step i j t (fun z u => keep z (by omega)) d
  have := bound m (by omega)
  omega

theorem recency_exact (step : ∀ n, r (n+1) = updateRecent (r n) (e n)) :
    Good true (fun n => emitRank (r n) (e n)) ↔ ¬ RabinHit e := by
  refine ⟨even_emission step,fun no => ?_⟩
  obtain ⟨k,h⟩ := peak_exists (fun n => rank_cap (r n) (e n))
  cases t : EvenP k
  · exact (no (odd_emission step ⟨k,h,t⟩)).elim
  · exact ⟨k,h,t⟩

end Index
