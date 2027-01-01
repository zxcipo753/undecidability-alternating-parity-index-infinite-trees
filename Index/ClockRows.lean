module
public import Index.ClockChecks
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open Effective

inductive Check where
  | flag (p : Claims → Prop)
  | both (p q : Check)
  | either (p q : Check)
  | step (p : Check)

def holds (e : Edges X) (l : X → Claims) : Check → X → Prop
  | .flag p, y => p (l y)
  | .both p q, y => holds e l p y ∧ holds e l q y
  | .either p q, y => holds e l p y ∨ holds e l q y
  | .step p, y => ∀ z, e false y z → holds e l p z

def checked (e : Edges X) (l : X → Claims) (p : Check) := ∀ y, holds e l p y

theorem check_resolution (l : X → Claims) {t : Tree X} (h : Resolution e x t)
    (p : Check) (w : checked e l p) : checked treeEdges (l ∘ t) p := by
  suffices ∀ u, holds e l p (t u) → holds treeEdges (l ∘ t) p u from fun u => this u (w _)
  clear w
  induction p with
  | flag => exact fun _ => id
  | both _ _ f g => exact fun u y => ⟨f u y.1,g u y.2⟩
  | either _ _ f g => exact fun u => Or.imp (f u) (g u)
  | step _ f =>
    intro u r z d
    change z = false :: u at d
    subst z
    exact f _ (r _ (h.2 _ _))

theorem check_iso (f : Addr ≃ X) (h : ∀ d u y, e d (f u) y ↔ y = f (d::u))
    (l : X → Claims) (p : Check) :
    checked e l p ↔ checked treeEdges (l ∘ f) p := by
  unfold checked
  rw [← f.forall_congr_right]
  apply forall_congr'
  intro u
  induction p generalizing u with
  | flag => rfl
  | both _ _ a b => exact and_congr (a u) (b u)
  | either _ _ a b => exact or_congr (a u) (b u)
  | step _ a =>
    simp only [holds,h,treeEdges,forall_eq,a]

def tick (i : Bool) : ℕ → Check
  | 0 => .flag (fun p => p (some (i,some true)))
  | n+1 => .both (.flag (fun p => p (some (i,some false)))) (.step (tick i n))

def clockRow (i : Bool) (n : ℕ) : Check :=
  .either (.flag (fun p => ¬ p (some (i,none)))) (.step (.step (.step (tick i n))))

def clockTest (n : ℕ) := Check.both (clockRow false n) (clockRow true n)

theorem tree_clock (p : Tree Claims) (n : ℕ) :
    checked treeEdges p (clockTest n) ↔
    ∀ u i, p u (some (i,none)) → holds treeEdges p (tick i n) (false::false::false::u) := by
  unfold checked
  refine forall_congr' (fun u => ?_)
  simp only [clockTest,clockRow,holds,treeEdges,forall_eq,Bool.forall_bool]
  simp only [imp_iff_not_or]

variable {G : Type} [Listable Q] [Listable G] [Inhabited G]
    (M : MachineRule Q (Sheet G)) (a b c : G)

def claimAt (n : ℕ) (t : Board J) (u : Addr) : Claims
  | some (i,none) => rowLang J M a b c i n (subtree t u)
  | j => auditFlag M a b c J j (subtree t u)

def timedPart (J : Band) (Q : Type) [Listable Q] (c : G) (i : Bool) (n : ℕ) :=
  PrefixLang J (List.replicate n (.inl (i,cell Q c))) (TaggedTail (cell Q (default : G)) i)

theorem tick_read (t : Board J) (p : Tree Claims) (i : Bool)
    (r : ∀ u v, p u (some (i,some v)) ↔ auditFlag M a b c J (some (i,some v)) (subtree t u))
    (n : ℕ) (u : Addr) :
    holds treeEdges p (tick i n) u ↔ timedPart J Q c i n (subtree t u) := by
  induction n generalizing u with
  | zero => exact r u true
  | succ n ih =>
    simp only [tick,holds,treeEdges,forall_eq,r,ih,timedPart,List.replicate_succ,Effective.prepend,
      auditFlag,front,List.foldr,Effective.letterStep,descend_twice,List.singleton_append,and_true]

theorem row_read (t : Board J) (n : ℕ) (i : Bool) (u : Addr) :
    rowLang J M a b c i n (subtree t u) ↔
    auditFlag M a b c J (some (i,none)) (subtree t u) ∧
      timedPart J Q c i n (subtree t (false::false::false::u)) := by
  simp only [rowLang,opening,tagWord,List.map,List.cons_append,List.nil_append,Effective.prepend,
    auditFlag,front,List.foldr,Effective.letterStep,timedPart,descend_twice,
    and_true,and_assoc]

theorem claim_ok (n : ℕ) (t : Board J) :
    soundFlags M a b c (fun u => (t u,claimAt M a b c n t u)) ∧
    checked treeEdges (claimAt M a b c n t) (clockTest n) := by
  constructor
  · intro u j
    rcases j with _|⟨i,_|v⟩
    · exact id
    · exact fun h => ((row_read M a b c t n i u).mp h).1
    · exact id
  · rw [tree_clock]
    intro u i h
    exact (tick_read M a b c t _ i (fun _ _ => Iff.rfl) _ _).mpr
      ((row_read M a b c t n i u).mp h).2

theorem clock_sound (n : ℕ) (t : Tree (Annotated J)) (h : soundFlags M a b c t)
    (w : checked treeEdges (Prod.snd ∘ t) (clockTest n)) (u : Addr) (j : Flag) :
    (t u).2 j → claimAt M a b c n (Prod.fst ∘ t) u j := by
  rcases j with _|⟨i,_|v⟩
  · exact h _ _
  · intro k
    apply (row_read M a b c _ n i u).mpr
    refine ⟨h _ _ k,?_⟩
    have r := (tree_clock _ _).mp w u i k
    apply (tick_read M a b c _ (claimAt M a b c n (Prod.fst ∘ t)) i (fun _ _ => Iff.rfl) _ _).mp
    generalize false :: false :: false :: u = y at r ⊢
    clear w k
    induction n generalizing y with
    | zero => exact h _ _ r
    | succ n ih =>
      simp only [tick,holds,treeEdges,forall_eq] at r ⊢
      refine ⟨h _ _ r.1,?_⟩
      have z := ih _ r.2
      exact (tick_read M a b c _ _ i (fun _ _ => Iff.rfl) _ _).mpr
        ((tick_read M a b c _ _ i (fun _ _ => Iff.rfl) _ _).mp z)
  · exact h _ _

end SerialProof
end Index
