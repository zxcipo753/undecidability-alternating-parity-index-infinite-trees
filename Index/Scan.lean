module
public import Index.Compose
@[expose] public section
namespace Index
open scoped Classical
variable {A I Q : Type} {J : Band}

theorem iff_language {L K : Tree A → Prop} (h : Recognizes J L)
    (e : ∀ t, L t ↔ K t) : Recognizes J K := by
  rwa [← funext (fun t => propext (e t))]

theorem union_test {L K : Tree A → Prop} (h : Recognizes J L) (k : Recognizes J K) :
    Recognizes J (fun t => L t ∨ K t) := by
  let F : Positive Bool := ⟨fun P => P false ∨ P true,fun _ _ m => Or.imp (m _) (m _)⟩
  exact positive_closure (L := fun i : Bool => if i then K else L)
    (by intro i; cases i; exact h; exact k) F

def nextTest (B : Test J A Q) (q : Q) (d : Bool) : Test J A (Option Q) where
  delta s a P := match s with
    | none => P (d,some q,base J)
    | some r => B.delta r a (fun x => P (x.1,some x.2.1,x.2.2))
  mono s _ _ _ h := by
    cases s
    · exact h _
    · exact B.mono _ _ _ _ (fun _ => h _)

theorem descend {L : Tree A → Prop} (h : Recognizes J L) (d : Bool) :
    Recognizes J (fun t => L (subtree t [d])) := by
  obtain ⟨Q,fin,B,q,e⟩ := h
  refine ⟨_,inferInstanceAs (Fintype (Option Q)),nextTest B q d,none,fun t => ?_⟩
  unfold Accept
  rw [one_step (run_bound _ _)]
  change Win (run (nextTest B q d) t) true ([d],some q) ↔ L (subtree t [d])
  rw [subtree_exact,← e]
  exact embed (run_bound B _) (fun z => (z.1,some z.2))
    (by rintro ⟨u,r⟩ ⟨v,s⟩; simp) (fun _ _ => Iff.rfl) ([],q)

def direct (J : Band) : Machine J Unit where
  delta _ a P := chooseAt a.1 (fun i => P (i,(),a.2))
  mono _ _ _ _ h := choice_mono (fun _ => h _)

theorem game_test (J : Band) : Recognizes J (fun t : Board J => W t) := by
  refine ⟨Unit,inferInstance,direct J,(),fun t => ?_⟩
  exact embed (board_bound t) (fun u => (u,()))
    (fun _ _ h => congrArg Prod.fst h) (fun _ _ => Iff.rfl) []

theorem probe_test (J : Band) (i : I) (l : List I) :
    Recognizes J (fun t : Board J => W (probe i l t)) := by
  induction l with
  | nil => exact game_test _
  | cons j l ih =>
    by_cases h : i = j
    · simp only [probe,ite_eq_left h]; exact descend (game_test _) false
    · simp only [probe,ite_eq_right h]; exact descend ih true

def everywhere (J : Band) (P : A → Prop) : Test J A Unit where
  delta _ a S := P a ∧ ∀ i, S (i,(),sink J true)
  mono _ _ _ _ m h := ⟨h.1,fun i => m _ (h.2 i)⟩

def somewhere (J : Band) (P : A → Prop) : Test J A Unit where
  delta _ a S := P a ∨ ∃ i, S (i,(),sink J false)
  mono _ _ _ _ m := Or.imp id (fun ⟨i,l⟩ => ⟨i,m _ l⟩)

theorem constant_good (b : Bool) {c : ℕ → ℕ} (e : ∀ i, c i = color J (sink J b)) : Good b c :=
  ⟨_,⟨⟨0,fun i _ => (e i).le⟩,fun i => ⟨i,le_rfl,e i⟩⟩,sink_color b⟩

theorem all_exact (J : Band) (P : A → Prop) (t : Tree A) :
    Accept (everywhere J P) () t ↔ ∀ u, P (t u) := by
  constructor
  · rintro ⟨R,h⟩
    have dom : ∀ u, R.dom (u,()) := by
      intro u
      induction u with
      | nil => exact h
      | cons i u ih =>
        have l : (run (everywhere J P) t).step (u,()) (R.edge (u,())) := R.play _ ih
        exact R.stay _ _ _ (l.2 i)
    intro u
    have l : (run (everywhere J P) t).step (u,()) (R.edge (u,())) := R.play _ (dom u)
    exact l.1
  · intro h
    exact ⟨⟨fun _ => True,fun _ k _ => k = color J (sink J true),
      fun x _ => ⟨h x.1,fun _ => rfl⟩,fun _ _ _ _ => trivial,
      fun _ _ e => constant_good true e⟩,trivial⟩

theorem some_exact (J : Band) (P : A → Prop) (t : Tree A) :
    Accept (somewhere J P) () t ↔ ∃ u, P (t u) := by
  constructor
  · intro h
    by_contra no
    apply excludes h
    refine ⟨⟨fun _ => True,fun _ k _ => k = color J (sink J false),?_,
      fun _ _ _ _ => trivial,fun _ _ e => constant_good false e⟩,trivial⟩
    intro x _ a
    rcases a with s|⟨_,e⟩
    · exact no ⟨x.1,s⟩
    · exact e rfl
  · rintro ⟨u,h⟩
    let G := run (somewhere J P) t
    have w : Win G true (u,()) := (one_step (run_bound _ _) _).mpr (Or.inl h)
    clear h
    induction u with
    | nil => exact w
    | cons i u ih =>
      exact ih ((one_step (run_bound _ _) _).mpr (Or.inr ⟨i,w⟩))

variable {K : I → Tree A → Prop}

theorem all_queries [Fintype I] (ok : ∀ i, Recognizes J (K i))
    (P : Signals A I → Prop)
    (m : ∀ a (x y : I → Prop), (∀ i, x i → y i) → P (a,x) → P (a,y)) :
    Recognizes J (fun t => ∀ u, P (sample K t u)) := by
  have h : MonotoneInput (everywhere J P) :=
    fun _ a x y _ l p => ⟨m a x y l p.1,p.2⟩
  exact iff_language (compile_queries h () ok) (fun _ => all_exact _ _ _)

theorem some_queries [Fintype I] (ok : ∀ i, Recognizes J (K i))
    (P : Signals A I → Prop)
    (m : ∀ a (x y : I → Prop), (∀ i, x i → y i) → P (a,x) → P (a,y)) :
    Recognizes J (fun t => ∃ u, P (sample K t u)) := by
  have h : MonotoneInput (somewhere J P) :=
    fun _ a x y _ l => Or.imp (m a x y l) id
  exact iff_language (compile_queries h () ok) (fun _ => some_exact _ _ _)

end Index
