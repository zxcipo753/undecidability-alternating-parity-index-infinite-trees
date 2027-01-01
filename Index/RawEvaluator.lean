module
public import Index.Graft
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

structure BranchTest (J : Band) (A Q : Type) where
  act : Q → A → (Bool → Atom J Q → Prop) → Prop
  mono : ∀ q a P T, (∀ b z, P b z → T b z) → act q a P → act q a T

def branchGame (e : Edges X) (l : X → A) (B : BranchTest J A Q) : Arena (X × Q) where
  step z P := B.act z.2 (l z.1) fun b a =>
    realize b e a.1 z.1 (fun y => P (color J a.2.2) (y,a.2.1))
  mono _ _ _ h := B.mono _ _ _ _ (fun _ _ => realize_mono (fun _ _ => h _ _))

theorem branch_bound (e : Edges X) (l : X → A) (B : BranchTest J A Q) :
    Bounded (branchGame e l B) (J.lo + J.width) := by
  intro z P T h
  exact B.mono _ _ _ _ (fun _ a => realize_mono (fun _ _ =>
    h _ (Nat.add_lt_add_left a.2.2.isLt _) _))

def splitModes (B : BranchTest J A Q) : Test J A (Bool × Q) where
  delta q a P := B.act q.2 a fun b z => P (z.1,(b,z.2.1),z.2.2)
  mono _ _ _ _ h := B.mono _ _ _ _ (fun _ _ => h _)

theorem pull_game {Y : Type} {G : Arena X} {H : Arena Y} {n : ℕ} (cap : Bounded G n)
    (f : Y → X) (h : ∀ z P, G.step (f z) P ↔ H.step z (fun k y => P k (f y))) (x : Y) :
    Win H true x ↔ Win G true (f x) := by
  have lift (b : Bool) (w : Win G b (f x)) : Win H b x := by
    obtain ⟨R,r⟩ := w
    refine ⟨⟨R.dom ∘ f,fun z k y => R.edge (f z) k (f y),?_,
      fun _ _ _ v => R.stay _ _ _ v,fun p => R.parity (f ∘ p)⟩,r⟩
    intro z t
    cases b
    · exact fun v => R.play _ t ((h z (fun k y => ¬ R.edge (f z) k y)).mpr v)
    · exact (h z _).mp (R.play _ t)
  exact ⟨fun v => (determined cap _).resolve_right (fun r => excludes v (lift false r)),lift true⟩

theorem split_modes (e : Edges X) (l : X → A) (B : BranchTest J A Q) (x : X) (q : Q) :
    Win (mixed e l (splitModes B) (fun a => a.2.1.1)) true (x,false,q) ↔
      Win (branchGame e l B) true (x,q) :=
  pull_game (H := mixed e l (splitModes B) (fun a => a.2.1.1)) (branch_bound e l B)
    (fun z => (z.1,z.2.2)) (fun _ _ => Iff.rfl) (x,false,q)

theorem restrict_game {Y : Type} {G : Arena X} {H : Arena Y} {n : ℕ} (cap : Bounded H n)
    (f : X → Y)
    (forward : ∀ x P, (∀ k z, P k z → Win H true z) →
      H.step (f x) P → G.step x (fun k z => P k (f z)))
    (back : ∀ x P, (∀ k z, Win H true z → P k z) →
      G.step x (fun k z => P k (f z)) → H.step (f x) P) (x : X) :
    Win H true (f x) ↔ Win G true x := by
  have down (b : Bool) (w : Win H b (f x)) : Win G b x := by
    obtain ⟨R,r⟩ := w
    refine ⟨⟨R.dom ∘ f,fun z k y => R.edge (f z) k (f y),?_,
      fun _ _ _ v => R.stay _ _ _ v,fun p => R.parity (f ∘ p)⟩,r⟩
    intro z t
    cases b
    · exact fun v => R.play _ t (back z (fun k y => ¬ R.edge (f z) k y)
        (fun _ _ a w => excludes a ⟨R,R.stay _ _ _ w⟩) v)
    · exact forward z _ (fun _ _ w => ⟨R,R.stay _ _ _ w⟩) (R.play _ t)
  exact ⟨down true,fun v => (determined cap _).resolve_right (fun r => excludes v (down false r))⟩

abbrev Guides (J : Band) := ∀ k : Bool × Bool, Guide J k.1 k.2
variable {T : Bool → Type} (B : ∀ i, Machine J (T i)) (q : ∀ i, T i)
    (m : ∀ i, Mode J (T i)) (C : Guides J)

abbrev Seats (T : Bool → Type) (C : Guides J) :=
  Bool ⊕ (Sigma T ⊕ (Σ k, Stage (C k).State))

def seat (k : Bool × Bool) (z : Stage (C k).State) : Seats T C := .inr (.inr ⟨k,z⟩)

def judge : BranchTest J (Letter J) (Seats T C) where
  act z a P := match z with
    | .inl i =>
      let b := EvenP (color J a.2)
      if a.1 then P i (false,seat C (b,i) (none,(C (b,i)).q),base J)
      else if b then P (!i) (false,.inl (!i),base J)
      else P i (false,.inr (.inl ⟨i,q i⟩),base J)
    | .inr (.inl t) => (B t.1).delta t.2 a fun w =>
      P (m t.1 w) (w.1,.inr (.inl ⟨t.1,w.2.1⟩),w.2.2)
    | .inr (.inr t) =>
      (padded (C t.1).B).delta t.2 (a,fun j => P j (true,.inl j,base J))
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

def answer (e : Edges X) (l : X → Letter J) (x : X) (i : Bool) :=
  Win (branchGame e l (judge B q m C)) true (x,.inl i)

def voteAt (e : Edges X) (a : X → Bool → Prop) (d : Bool) (x : X) (i : Bool) :=
  realize i e d x (fun y => a y i)

theorem judge_leaf (e : Edges X) (l : X → Letter J) (x : X) (i : Bool) :
    Win (branchGame e l (judge B q m C)) true (x,.inr (.inl ⟨i,q i⟩)) ↔
      Win (mixed e l (B i) (m i)) true (x,q i) :=
  embed (H := branchGame e l (judge B q m C)) (mixed_bound e l (B i) (m i)) (fun z => (z.1,.inr (.inl ⟨i,z.2⟩)))
    (by rintro ⟨_,_⟩ ⟨_,_⟩; simp) (fun _ _ => Iff.rfl) (x,q i)

theorem judge_call (e : Edges X) (l : X → Letter J) (x : X) (b i : Bool) :
    Win (branchGame e l (judge B q m C)) true (x,seat C (b,i) (none,(C (b,i)).q)) ↔
      audition (C (b,i)) e l (voteAt e (answer B q m C e l) true) x := by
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

theorem answer_leaf (a : l x = (tags J).leaf) (i : Bool) :
    answer B q m C e l x i ↔
      realize i e false x (fun y => Win (mixed e l (B i) (m i)) true (y,q i)) := by
  rw [answer,one_step (branch_bound _ _ _)]
  simp only [branchGame,judge,a,tags,sink_color,Bool.false_eq_true,ite_false]
  exact iff_of_eq (congrArg (realize i e false x) (funext fun y => propext (judge_leaf B q m C e l y i)))

theorem answer_neg (a : l x = (tags J).neg) (i : Bool) :
    answer B q m C e l x i ↔ voteAt e (answer B q m C e l) false x (!i) := by
  rw [answer,one_step (branch_bound _ _ _)]
  simp only [branchGame,judge,a,tags,sink_color,Bool.false_eq_true,ite_false,ite_true]
  rfl

theorem answer_call {b : Bool} (a : l x = (tags J).game b) (i : Bool) :
    answer B q m C e l x i ↔ realize i e false x (fun y =>
      audition (C (b,i)) e l (voteAt e (answer B q m C e l) true) y) := by
  rw [answer,one_step (branch_bound _ _ _)]
  change (judge B q m C).act (.inl i) (l x) (fun j z => realize j e z.1 x (fun y =>
    Win (branchGame e l (judge B q m C)) true (y,z.2.1))) ↔ _
  rw [a]
  let F := fun d => realize i e false x (fun y => Win (branchGame e l (judge B q m C))
    true (y,seat C (d,i) (none,(C (d,i)).q)))
  change F (EvenP (color J (sink J b))) ↔ _
  rw [sink_color]
  exact iff_of_eq (congrArg (realize i e false x) (funext fun y => propext (judge_call B q m C e l y b i)))

end SerialProof
end Index
