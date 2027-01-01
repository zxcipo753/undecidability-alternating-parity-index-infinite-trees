module
public import Index.Presentation
@[expose] public section
namespace Index
namespace PrefixTopology
variable {J : Band} {A Q : Type} {B : Test J A Q} {L : Tree A → Prop}
set_option maxHeartbeats 1000000

def Agree : ℕ → Tree A → Tree A → Prop
  | 0,_,_ => True
  | n+1,t,u => t [] = u [] ∧ ∀ d, Agree n (subtree t [d]) (subtree u [d])

theorem truncate {n m : ℕ} {t u : Tree A} (h : Agree m t u) (le : n ≤ m) : Agree n t u := by
  induction n generalizing m t u with
  | zero => trivial
  | succ n ih =>
    cases m
    · omega
    · exact ⟨h.1,fun d => ih (h.2 d) (by omega)⟩

def closure (L : Tree A → Prop) (t : Tree A) := ∀ n, ∃ u, Agree n t u ∧ L u
def Closed (L : Tree A → Prop) := ∀ t, closure L t → L t
def OpenSet (L : Tree A → Prop) := Closed (fun t => ¬ L t)

theorem extends_self (t : Tree A) (l : L t) : closure L t := by
  intro n
  refine ⟨t,?_,l⟩
  clear l
  induction n generalizing t with
  | zero => trivial
  | succ n ih => exact ⟨rfl,fun _ => ih _⟩

theorem unfold_accept (B : Test J A Q) (q : Q) (t : Tree A) :
    Accept B q t ↔ B.delta q (t []) (fun z => Accept B z.2.1 (subtree t [z.1])) := by
  unfold Accept
  rw [one_step (run_bound B t)]
  simp only [run]
  exact iff_of_eq (congrArg (B.delta q _) (funext fun z => propext (subtree_exact B t _ _)))

theorem closure_step [Fintype Q] {q : Q} {t : Tree A} (h : closure (Accept B q) t) :
    B.delta q (t []) (fun z => closure (Accept B z.2.1) (subtree t [z.1])) := by
  classical
  choose u a b using h
  let f := fun n (z : Bool × Q) => decide (Accept B z.2 (subtree (u (n+1)) [z.1]))
  obtain ⟨g,w⟩ := often_some (P := fun n y => f n = y) (fun i => ⟨i,le_rfl,_,rfl⟩)
  obtain ⟨j,_,r⟩ := w 0
  have d := (unfold_accept B q _).mp (b (j+1))
  rw [← (a (j+1)).1] at d
  apply B.mono _ _ _ _ _ d
  intro z v n
  obtain ⟨i,l,e⟩ := w n
  have s : f j (z.1,z.2.1) = true := decide_eq_true v
  rw [r,← e] at s
  exact ⟨_,truncate ((a (i+1)).2 z.1) l,of_decide_eq_true s⟩

theorem even_closed [Fintype Q] {c : Color J} (ev : EvenP (color J c) = true)
    (s : Supports B [c]) (q : Q) : Closed (Accept B q) := by
  intro t h
  let D := fun z : Pos Q => closure (Accept B z.2) (subtree t z.1)
  let E := fun (_ : Pos Q) k y => k = color J c ∧ D y
  refine ⟨⟨D,E,?_,fun _ _ _ h => h.2,fun _ _ p => ?_⟩,?_⟩
  · intro x a
    have z := closure_step a
    apply s _ _ _ _ _ z
    rintro v e l
    have eq : v.2.2 = c := List.mem_singleton.mp e
    refine ⟨congrArg _ eq,?_⟩
    rw [descend_twice] at l
    exact l
  · exact ⟨_,⟨⟨0,fun i _ => (p i).1.le⟩,fun i => ⟨i,le_rfl,(p i).1⟩⟩,ev⟩
  · change closure (Accept B q) (subtree t [])
    rwa [show subtree t [] = t from funext (fun u => by simp [subtree])]

def pruned (D : NPTA J A Q) (K : Band) (c : Color K) : Test K A Q where
  delta q a P := (∃ t, Accept (nondetTest D) q t) ∧ ∃ k f, D q a k f ∧ ∀ d, P (d,f d,c)
  mono _ _ _ _ h := fun ⟨v,k,f,s,t⟩ => ⟨v,k,f,s,fun i => h _ (t i)⟩

variable {K : Band}

theorem prune_support (D : NPTA J A Q) (c : Color K) : Supports (pruned D K c) [c] :=
  fun _ _ _ _ h ⟨v,k,f,s,t⟩ => ⟨v,k,f,s,fun i => h _ (by simp) (t i)⟩

theorem prune_exact [Fintype Q] (D : NPTA J A Q) {c : Color K} (ev : EvenP (color K c) = true)
    (q : Q) (t : Tree A) :
    Accept (pruned D K c) q t ↔ closure (Accept (nondetTest D) q) t := by
  have sub (q : Q) (t : Tree A) : Accept (nondetTest D) q t → Accept (pruned D K c) q t := by
    intro a
    let H := fun z : Pos Q => Accept (nondetTest D) z.2 (subtree t z.1)
    let E := fun (_ : Pos Q) k y => k = color K c ∧ H y
    refine ⟨⟨H,E,?_,fun _ _ _ h => h.2,fun _ _ p => ?_⟩,?_⟩
    · intro x w
      obtain ⟨k,f,h,r⟩ := (unfold_accept _ _ _).mp w
      refine ⟨⟨_,w⟩,k,f,h,fun i => ⟨rfl,?_⟩⟩
      simpa only [descend_twice,List.singleton_append] using r i
    · exact ⟨_,⟨⟨0,fun i _ => (p i).1.le⟩,fun i => ⟨i,le_rfl,(p i).1⟩⟩,ev⟩
    · change Accept (nondetTest D) q (subtree t [])
      rwa [show subtree t [] = t from funext (fun u => by simp [subtree])]
  constructor
  · intro w n
    induction n generalizing q t with
    | zero =>
      obtain ⟨⟨u,v⟩,_⟩ := (unfold_accept _ _ _).mp w
      exact ⟨u,trivial,v⟩
    | succ n ih =>
      obtain ⟨_,k,f,h,r⟩ := (unfold_accept _ _ _).mp w
      choose u g a using fun i => ih _ _ (r i)
      refine ⟨joinAt (t []) (u false) (u true),⟨rfl,fun i => ?_⟩,?_⟩
      · rw [join_children]
        cases i <;> exact g _
      · apply (join_exact _ _ _ _ _).mpr
        refine ⟨k,f,h,fun i => ?_⟩
        cases i <;> exact a _
  · intro w
    apply even_closed ev (prune_support _ _) q t
    intro n
    obtain ⟨u,g,a⟩ := w n
    exact ⟨u,g,sub q u a⟩

end PrefixTopology
end Index
