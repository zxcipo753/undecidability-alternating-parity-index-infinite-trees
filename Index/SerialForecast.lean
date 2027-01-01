module
public import Index.SerialPlay
public import Index.Forecasts
@[expose] public section
namespace Index
open Mark
variable {X : Type} {J : Band}

def markedStep (K : Band) : Test K (Letter K × Mark) Unit where
  delta _ s P := legal s.1.1 s.2 (fun i => P (i,(),s.1.2))
  mono _ s _ _ m := by
    unfold legal
    split
    · exact fun ⟨i,h⟩ => ⟨i,m _ h⟩
    · cases s.2 with
      | free => exact fun v i => m _ (v i)
      | force i => exact m _
      | stop => exact id

theorem linear_skeleton (K : Band) : LinearDirections (markedStep K) := by
  intro q s P h
  refine ⟨fun _ => ((),s.1.2),?_⟩
  simp only [markedStep,legal, and_true] at *
  exact h

theorem linear_forecast (a : Pair J false) : LinearDirections (forecast a) := by
  intro q s P h
  simp only [forecast] at h ⊢
  split at h
  · rename_i r
    obtain ⟨i,c,t,z,p⟩ := h
    exact ⟨fun _ => (t,c),by rw [ite_eq_left r]; exact ⟨i,c,t,z,p,rfl⟩⟩
  · rename_i r
    rcases h with ⟨i,⟨v,c,t,z,p⟩|⟨v,⟨c,t,z,p⟩,b⟩⟩
    · exact ⟨fun _ => (t,c),by rw [ite_eq_right r]; exact ⟨i,Or.inl ⟨v,c,t,z,p,rfl⟩⟩⟩
    · refine ⟨fun d => if d = i then (t,c) else (none,a.high),?_⟩
      rw [ite_eq_right r]
      exact ⟨i,Or.inr ⟨v,⟨c,t,z,p,ite_eq_left rfl⟩,b,ite_eq_right (by cases i <;> decide)⟩⟩

theorem linear_challenge (a : Pair J true) : LinearDirections (dualTest (guardTest a)) := by
  intro q s P h
  have pick : ∃ i c t, Challenge a s q c t ∧ P (i,t,c) := by
    by_contra no
    exact h (fun i c t r p => no ⟨i,c,t,r,p⟩)
  obtain ⟨i,c,t,r,p⟩ := pick
  exact ⟨fun _ => (t,c),fun bad => bad i c t r ⟨p,rfl⟩⟩

theorem skeleton_play (g : Board J) (f : Tree Mark) :
    Accept (markedStep J) () (fun u => (g u,f u)) ↔ Win (modified g f) true [] :=
  embed (by
    refine (show Bounded (modified g f) (J.lo+J.width) from ?_)
    intro u P S h
    have m := h (color J (g u).2) (Nat.add_lt_add_left (g u).2.isLt _)
    simp only [modified,legal]
    split
    · exact fun ⟨i,t⟩ => ⟨i,m _ t⟩
    · cases f u with
      | free => exact fun t i => m _ (t i)
      | stop => exact id
      | force i => exact m _) (fun u => (u,())) (fun _ _ h => congrArg Prod.fst h)
    (fun _ _ => Iff.rfl) []

def SerialWin (e : Edges X) (x : X) (g : X → Letter J) (f : X → Mark) :=
  (∀ t, Resolution e x t → PathCheck (g ∘ t) (f ∘ t)) ∧
    Win (choiceGame true e (fun y => (g y,f y)) (markedStep J)) true (x,())

theorem serial_win_exact {e : Edges X} (m : FullEdges e) (x : X)
    (g : X → Letter J) (f : X → Mark) :
    SerialWin e x g f ↔ (∀ t, Resolution e x t → PathCheck (g ∘ t) (f ∘ t)) ∧
      ∃ t, Resolution e x t ∧ Win (modified (g ∘ t) (f ∘ t)) true [] := by
  rw [SerialWin,choices_exact m (linear_skeleton J)]
  exact and_congr_right (fun _ => exists_congr (fun _ => and_congr_right (fun _ =>
    skeleton_play _ _)))

theorem serial_forecast {e : Edges X} (m : FullEdges e) (x : X)
    (g : X → Letter (up J)) (f : X → Mark) (r : X → Flags)
    (v : ∀ y, (g y).1 = false → Table (f y) (r y))
    {a : Pair J false} {c : Pair J true}
    (adj : color J a.high = color J a.low+1) (co : color J c.high = color J c.low+1) :
    (Win (choiceGame false e (fun y => (g y,r y)) (guardTest c)) true (x,none) ∧
      Win (choiceGame true e (fun y => (g y,r y)) (forecast a)) true (x,none)) ↔
      SerialWin e x g f := by
  rw [all_choices m (linear_challenge c),choices_exact m (linear_forecast a),
    serial_win_exact m]
  have valid (t : Tree X) : Valid (g ∘ t) (f ∘ t) (r ∘ t) := fun _ => v _
  constructor
  · rintro ⟨h,t,b,w⟩
    have all := fun u l => (path_test co (valid u)).mp (h u l)
    exact ⟨all,t,b,forecast_extract adj (valid t) (all t b) w⟩
  · rintro ⟨h,t,b,w⟩
    exact ⟨fun u l => (path_test co (valid u)).mpr (h u l),t,b,
      forecast_build adj (valid t) w⟩

theorem serial_raises {e : Edges X} (m : FullEdges e) {x : X}
    {g : X → Letter J} {f h : X → Mark}
    (inc : ∀ y, (g y).1 = false → Raises (f y) (h y)) :
    SerialWin e x g f → SerialWin e x g h := by
  rw [serial_win_exact m,serial_win_exact m]
  rintro ⟨all,t,r,w⟩
  refine ⟨?_,t,r,(raises_game (g := g ∘ t) (f := f ∘ t) (h := h ∘ t)
    (fun _ => inc _) ⟨all _ r,w⟩).2⟩
  intro u s p b often
  apply all u s p b
  intro n
  obtain ⟨i,l,a,k⟩ := often n
  refine ⟨i,l,a,?_⟩
  rcases inc _ a with v|⟨_,j,v⟩
  · exact v.trans k
  · exact (show force j ≠ free by simp) (v.symm.trans k) |>.elim

end Index
