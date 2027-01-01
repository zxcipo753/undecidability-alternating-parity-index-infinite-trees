module
public import Index.OpenGame
@[expose] public section
namespace Index
variable {A Q V : Type} {J : Band} {D : OpenGame J A Q (Option V)}
    {c : Color J} {r : V → Color J} {L : Option V → Prop} {b : Bool}
    {s : Q} {ok : Scoped D (extendEnv r c) L} {t : Tree A} {e : Env V}

theorem move_win {X : Type} {G : Arena X} {x : X} {n : ℕ} (cap : Bounded G n)
    (h : Move G b x (fun _ => Win G b)) : Win G b x := by
  cases b
  · apply (determined cap x).resolve_left
    intro yes
    apply h
    exact G.mono _ _ _ (fun _ _ y z => excludes y z) ((one_step cap x).mp yes)
  · exact (one_step cap x).mpr h

theorem open_result (D : OpenGame J A Q V) (q : Q) (t : Tree A) (e : Env V) (b : Bool)
    (u : Addr) : Outcome b (succeeds D q t e) u ↔ Win (openRun D t e) b (u,q) := by
  cases b
  · exact ⟨fun h => (determined (open_bound D t e) _).resolve_left h,
      fun h y => excludes y h⟩
  · rfl

theorem tie_escape {z : Pos Q} (w : Win (openRun (tie D s c ok) t e) b z) :
    Win (openRun D t (extendEnv e (succeeds (tie D s c ok) s t e))) b z := by
  let F := tie D s c ok
  obtain ⟨R,h⟩ := w
  refine ⟨⟨R.dom,R.edge,?_,R.stay,R.parity⟩,h⟩
  rintro ⟨u,q⟩ d
  rw [side_move,side_extend]
  have m := (side_move F t e b u q _).mp (R.play _ d)
  rw [tie_side] at m
  refine side_mono ?_ (fun _ _ _ => id) m
  rintro (_|v) a
  · apply (open_result F s t e b u).mpr
    apply move_win (open_bound F t e)
    rw [side_move,tie_side]
    have root : sideStep D b s (t u) (extendEnv (answers b e u) (EvenP (color J c) = b))
        (exits J u (fun _ => Win (openRun F t e) b) ∘ boost c) :=
      side_mono (fun _ => id) (fun _ _ _ y => ⟨R,R.stay _ _ _ y⟩) a
    refine side_mono ?_ (fun _ _ _ => id) root
    rintro (_|v) p
    · exact root
    · exact p
  · exact a

def returnEdge (D : OpenGame J A Q (Option V)) (s : Q) (c : Color J)
    (E : Pos Q → Val (Pos Q)) (x : Pos Q) (k : ℕ) (y : Pos Q) :=
  (E x k y ∧ D.rank x.2 ≤ D.rank y.2 ∧ k ≤ color J (D.rank y.2)) ∨
  (D.rank x.2 ≤ c ∧ ∃ j, E (x.1,s) j y ∧ j ≤ color J (D.rank y.2) ∧ k = max (color J c) j)

theorem return_parity {E : Pos Q → Val (Pos Q)} (fav : EvenP (color J c) = b)
    (h : ∀ (p : ℕ → Pos Q) (k : ℕ → ℕ), (∀ i, E (p i) (k i) (p (i+1))) → Good b k)
    (p : ℕ → Pos Q) (k : ℕ → ℕ) (path : ∀ i, returnEdge D s c E (p i) (k i) (p (i+1))) :
    Good b k := by
  by_cases over : ∃ i, c < D.rank (p i).2
  · obtain ⟨n,l⟩ := over
    have high : ∀ i, c < D.rank (p (n+i)).2 := by
      intro i
      induction i with
      | zero => exact l
      | succ i ih =>
        have z := (path (n+i)).resolve_right (fun y => (not_le.mpr ih) y.1)
        exact lt_of_lt_of_le ih z.2.1
    apply (good_tail n).mp
    apply h (fun i => p (n+i))
    intro i
    exact ((path (n+i)).resolve_right (fun y => (not_le.mpr (high i)) y.1)).1
  have bound : ∀ i, color J (D.rank (p i).2) ≤ color J c :=
    fun i => Nat.add_le_add_left (le_of_not_gt (fun z => over ⟨i,z⟩) : D.rank (p i).2 ≤ c) _
  have hit : ∀ i, E (p i) (k i) (p (i+1)) ∧ k i ≤ color J c ∨ k i = color J c := by
    intro i
    rcases path i with ⟨a,_,e⟩|⟨_,j,_,u,w⟩
    · exact Or.inl ⟨a,e.trans (bound _)⟩
    · exact Or.inr (w.trans (max_eq_left (u.trans (bound _))))
  by_cases often : Often (fun i => k i = color J c)
  · exact ⟨_,⟨⟨0,fun i _ => (hit i).elim And.right Eq.le⟩,often⟩,fav⟩
  obtain ⟨n,m⟩ := no_often often
  exact (good_tail n).mp (h (fun i => p (n+i)) _ (fun i =>
    ((hit (n+i)).resolve_right (m _ (Nat.le_add_right _ _))).1))

theorem tie_resume {U : Nodes} (fav : EvenP (color J c) = b)
    (all : ∀ v, Outcome b U v → Win (openRun D t (extendEnv e U)) b (v,s))
    {u : Addr} (a : Outcome b U u) :
    Win (openRun (tie D s c ok) t e) b (u,s) := by
  obtain ⟨R,h⟩ := uniform (openRun D t (extendEnv e U)) b
  let E := returnEdge D s c R.edge
  refine ⟨⟨R.dom,E,?_,?_,return_parity fav R.parity⟩,h _ (all _ a)⟩
  · rintro ⟨v,q⟩ l
    rw [side_move,tie_side]
    have z := (side_move _ _ _ b v q _).mp (R.play _ l)
    rw [side_extend] at z
    have reg : ∀ (i j : Color J), i ≤ j → color J i ≤ color J j :=
      fun _ _ le => Nat.add_le_add_left le _
    refine side_mono (fun _ => id)
      (fun y i j g => Or.inl ⟨g,i,reg _ _ j⟩) (side_scoped ok ?_ z)
    rintro (_|w) _ low x
    · have m := (side_move _ _ _ b v s _).mp (R.play _ (h _ (all v x)))
      rw [side_extend] at m
      refine side_mono ?_ ?_ m
      · rintro (_|i) y
        · exact fav
        · exact y
      · intro y _ j g
        exact Or.inr ⟨low,_,g,reg _ _ j,max_color c y.2.2⟩
    · exact x
  · rintro x k y (⟨g,_,_⟩|⟨_,_,g,_,_⟩) <;> exact R.stay _ _ _ g

end Index
