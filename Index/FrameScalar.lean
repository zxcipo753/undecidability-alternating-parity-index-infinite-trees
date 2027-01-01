module
public import Index.SerialLeaf
public import Index.ToModal
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
variable {X Q : Type} {G : Arena (X × Q)} {d : ℕ} {q : Q} {U : Preds X}
  {b : Bool} {x : X × Q}

-- Only exits of one specified color and destination state are cut.
-- Other exits of the same color remain active in the smaller game.
noncomputable def mask (G : Arena (X × Q)) (d : ℕ) (q : Q) (U : Preds X) : Arena (X × Q) where
  step x P := G.step x (fun k y => if k = d ∧ y.2 = q then U y.1 else P k y)
  mono _ _ _ h := G.mono _ _ _ (by intro k y; split; exact id; exact h _ _)

theorem mask_bound (cap : Bounded G (d+1)) : Bounded (mask G d q U) (d+1) := by
  intro x P S h
  apply cap
  intro k lt y
  split
  · exact id
  · exact h k lt y

theorem mask_play {P : Val (X × Q)} (h : Move (mask G d q U) b x P) :
    Move G b x (fun k y => if k = d ∧ y.2 = q then Outcome b U y.1 else P k y) := by
  cases b
  · intro m
    apply h
    apply G.mono _ _ _ _ m
    intro k y
    by_cases h : k = d ∧ y.2 = q <;> simp [h,Outcome]
  · exact h

theorem mask_escape (safe : ∀ u, Outcome b U u → Win G b (u,q))
    (w : Win (mask G d q U) b x) : Win G b x := by
  obtain ⟨R,h⟩ := w
  obtain ⟨S,all⟩ := uniform G b
  let E : (X × Q) → Val (X × Q) := fun u k v => if S.dom u then S.edge u k v
    else if k = d ∧ v.2 = q then S.dom v else R.edge u k v
  refine ⟨⟨fun u => R.dom u ∨ S.dom u,E,?_,?_,?_⟩,Or.inl h⟩
  · intro u hu
    by_cases j : S.dom u
    · simpa only [E,ite_eq_left j] using S.play u j
    apply move_mono _ (mask_play (R.play u (hu.resolve_right j)))
    rintro k ⟨v,r⟩
    simp only [E,ite_eq_right j]
    split
    next e =>
      have : r = q := e.2
      subst r
      exact fun p => all _ (safe _ p)
    next => exact id
  · intro u k v e
    unfold E at e
    split at e
    · exact Or.inr (S.stay _ _ _ e)
    · split at e
      · exact Or.inr e
      · exact Or.inl (R.stay _ _ _ e)
  · intro p c path
    by_cases hit : ∃ n, S.dom (p n)
    · obtain ⟨n,j⟩ := hit
      have tail : ∀ i, S.dom (p (n+i)) := by
        intro i
        induction i with
        | zero => exact j
        | succ i ih =>
          apply S.stay (p (n+i)) (c (n+i))
          simpa only [E,ite_eq_left ih,Nat.add_assoc] using path (n+i)
      apply (good_tail n).mp
      apply S.parity (fun i => p (n+i))
      intro i
      simpa only [E,ite_eq_left (tail i),Nat.add_assoc] using path (n+i)
    · apply R.parity p
      intro i
      have hn : ¬ S.dom (p i) := fun e => hit ⟨_,e⟩
      have z := path i
      simp only [E,ite_eq_right hn] at z
      split at z
      · exact False.elim (hit ⟨_,z⟩)
      · exact z

theorem mask_resume (cap : Bounded G (d+1)) (fav : EvenP d = b)
    (all : ∀ u, Outcome b U u → Win (mask G d q U) b (u,q))
    {u : X} (start : Outcome b U u) : Win G b (u,q) := by
  obtain ⟨R,a⟩ := uniform (mask G d q U) b
  let E : (X × Q) → Val (X × Q) := fun x k y => k ≤ d ∧
    (if k = d ∧ y.2 = q then R.dom y else R.edge x k y)
  refine ⟨⟨R.dom,E,?_,?_,?_⟩,a _ (all u start)⟩
  · intro x h
    apply bounded_move cap _ (mask_play (R.play x h))
    rintro k l ⟨v,r⟩ j
    refine ⟨by omega,?_⟩
    split at j
    next e =>
      rw [ite_eq_left e]
      obtain rfl : r = q := e.2
      exact a _ (all _ j)
    next e => rw [ite_eq_right e]; exact j
  · rintro x k y ⟨_,h⟩
    split at h
    · exact h
    · exact R.stay _ _ _ h
  · intro p c path
    by_cases h : Often (fun i => c i = d)
    · exact ⟨d,⟨⟨0,fun i _ => (path i).1⟩,h⟩,fav⟩
    · unfold Often at h
      push Not at h
      obtain ⟨n,h⟩ := h
      apply (good_tail n).mp
      apply R.parity (fun i => p (n+i))
      intro i
      have e := (path (n+i)).2
      rw [ite_eq_right (fun z => h _ (by omega) z.1)] at e
      exact e

noncomputable def returnMap (G : Arena (X × Q)) (d : ℕ) (q : Q) : Preds X →o Preds X where
  toFun U u := Win (mask G d q U) true (u,q)
  monotone' _ _ h u := by
    apply increasing
    intro y P
    apply G.mono
    intro k z
    split
    · exact h z.1
    · exact id

theorem scalar_exact (cap : Bounded G (d+1)) (q : Q) :
    let F := returnMap G d q
    let w := fun u => Win G true (u,q)
    w = muFix (EvenP d) F ∧ ∀ x, Win (mask G d q w) true x ↔ Win G true x := by
  intro F w
  have e : ∀ x, Win (mask G d q w) true x ↔ Win G true x := by
    intro x
    refine ⟨mask_escape (fun _ h => h),fun h => ?_⟩
    exact (determined (mask_bound cap) x).resolve_right
      (fun r => excludes h (mask_escape (fun u n => (determined cap (u,q)).resolve_left n) r))
  have wf : F w = w := funext (fun u => propext (e (u,q)))
  refine ⟨?_,e⟩
  cases sign : EvenP d
  · change w = F.lfp
    apply le_antisymm
    · apply F.le_lfp
      intro P pre u h
      by_contra no
      apply excludes h
      apply mask_resume (U := P) cap sign _ no
      intro v n
      exact (determined (mask_bound cap) (v,q)).resolve_left (fun r => n (pre v r))
    · exact F.lfp_le wf.le
  · change w = F.gfp
    apply le_antisymm
    · exact F.le_gfp wf.ge
    · refine F.gfp_le ?_
      intro P post u h
      exact mask_resume (U := P) cap sign (fun v m => post v m) h

end SerialProof
end Index
