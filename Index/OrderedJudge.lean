module
public import Index.OrderedPaths
public import Index.OrderedGraft
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
abbrev Guides (K J : Band) := ∀ k : Bool × Bool, Guide K J k.1 k.2
variable {T : Bool → Type} (B : ∀ i, Test J (Ink K W) (T i)) (q : ∀ i, T i)
    (m : ∀ i, SerialProof.Mode J (T i)) (C : Guides K J)

abbrev Seats (T : Bool → Type) (C : Guides K J) :=
  Bool ⊕ (Sigma T ⊕ (Σ k, Stage (C k).State))

def seat (k : Bool × Bool) (z : Stage (C k).State) : Seats T C := .inr (.inr ⟨k,z⟩)

def judge : BranchTest J (Ink K W) (Seats T C) where
  act z a P := match z with
    | .inl i =>
      let b := EvenP (color K (castGame a).2)
      if (castGame a).1 then P i (false,seat C (b,i) (none,(C (b,i)).q),base J)
      else if b then P (!i) (false,.inl (!i),base J)
      else P i (false,.inr (.inl ⟨i,q i⟩),base J)
    | .inr (.inl t) => (B t.1).delta t.2 a fun w =>
      P (m t.1 w) (w.1,.inr (.inl ⟨t.1,w.2.1⟩),w.2.2)
    | .inr (.inr t) =>
      (padded (C t.1).B).delta t.2 (castGame a,fun j => P j (true,.inl j,base J))
        fun w => P (directionMode t.1.1 t.1.2) (w.1,seat C t.1 w.2.1,w.2.2)
  mono z a P R h := by
    rcases z with i|(s|t)
    · dsimp only
      split
      · exact h _ _
      · split <;> exact h _ _
    · exact (B _).mono _ _ _ _ (fun _ => h _ _)
    · rcases t with ⟨k,(_|d),r⟩
      · exact fun ⟨i,v,w⟩ => ⟨i,h _ _ v,(C k).B.mono _ _ _ _ (fun _ => h _ _) w⟩
      · exact h _ _

def answer (e : Edges X) (l : X → Ink K W) (x : X) (i : Bool) :=
  Win (branchGame e l (judge B q m C)) true (x,.inl i)

theorem judge_leaf (e : Edges X) (l : X → Ink K W) (x : X) (i : Bool) :
    Win (branchGame e l (judge B q m C)) true (x,.inr (.inl ⟨i,q i⟩)) ↔
      Win (mixed e l (B i) (m i)) true (x,q i) :=
  embed (H := branchGame e l (judge B q m C)) (mixed_bound e l (B i) (m i)) (fun z => (z.1,.inr (.inl ⟨i,z.2⟩)))
    (by rintro ⟨_,_⟩ ⟨_,_⟩; simp) (fun _ _ => Iff.rfl) (x,q i)

theorem judge_call (e : Edges X) (l : X → Ink K W) (x : X) (b i : Bool) :
    Win (branchGame e l (judge B q m C)) true (x,seat C (b,i) (none,(C (b,i)).q)) ↔
      audition (C (b,i)) e (boardMark ∘ l) (voteAt e (answer B q m C e l) true) x := by
  let k := (b,i)
  unfold audition
  apply restrict_game (branch_bound e l (judge B q m C))
    (fun z => (z.1,seat C k z.2)) _ _ (x,none,(C k).q)
  · rintro ⟨y,(_|d),r⟩ P h
    · exact fun ⟨j,w,t⟩ => ⟨j,realize_mono (fun _ _ => h _ _) w,t⟩
    · exact id
  · rintro ⟨y,(_|d),r⟩ P h
    · exact fun ⟨j,w,t⟩ => ⟨j,realize_mono (fun _ _ => h _ _) w,t⟩
    · exact id

theorem answer_leaf (a : l x = (stamps K W).leaf) (i : Bool) :
    answer B q m C e l x i ↔
      realize i e false x (fun y => Win (mixed e l (B i) (m i)) true (y,q i)) := by
  rw [answer,one_step (branch_bound _ _ _)]
  simp only [branchGame,judge,a,stamps,castGame,tags,sink_color,Bool.false_eq_true,ite_false]
  exact iff_of_eq (congrArg (realize i e false x) (funext fun y => propext (judge_leaf B q m C e l y i)))

theorem answer_neg (a : l x = (stamps K W).neg) (i : Bool) :
    answer B q m C e l x i ↔ voteAt e (answer B q m C e l) false x (!i) := by
  rw [answer,one_step (branch_bound _ _ _)]
  simp only [branchGame,judge,a,stamps,castGame,tags,sink_color,Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem answer_call {b : Bool} (a : l x = (stamps K W).game b) (i : Bool) :
    answer B q m C e l x i ↔ realize i e false x (fun y =>
      audition (C (b,i)) e (boardMark ∘ l) (voteAt e (answer B q m C e l) true) y) := by
  rw [answer,one_step (branch_bound _ _ _)]
  change (judge B q m C).act (.inl i) (l x) (fun j z => realize j e z.1 x (fun y =>
    Win (branchGame e l (judge B q m C)) true (y,z.2.1))) ↔ _
  rw [a]
  let F := fun d => realize i e false x (fun y => Win (branchGame e l (judge B q m C))
    true (y,seat C (d,i) (none,(C (d,i)).q)))
  change F (EvenP (color K (sink K b))) ↔ _
  rw [sink_color]
  exact iff_of_eq (congrArg (realize i e false x) (funext fun y => propext (judge_call B q m C e l y b i)))

end OrderedGraph
end Index
