module
public import Index.OfferGame
public import Index.RawScan
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

def Entire (e : Edges X) (l : X → Letter J) (D : Board J → Prop) (x : X) :=
  ∀ t, Resolution e x t → Forms J D (l ∘ t)

def branchAt (l : X → Letter J) (x : X) (u : Addr) :=
  (l x = (tags J).neg ∧ u = [false]) ∨
  ∃ b v, l x = (tags J).game b ∧ u = (true::slot v) ++ [false]

theorem branch_ne {u : Addr} (h : branchAt l x u) : u ≠ [] := by
  rcases h with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> simp

theorem steer (f : X → Tree X) (r : ∀ y, Resolution e y (f y)) (w : X → Addr) (x : X) :
    ∃ t, Resolution e x t ∧ ∃ fresh : Addr → Prop, fresh [] ∧
      ∀ a, fresh a → w (t a) ≠ [] →
        fresh (w (t a) ++ a) ∧ t (w (t a) ++ a) = f (t a) (w (t a)) := by
  let read := fun z : X × Addr => f z.1 z.2
  let step := fun (z : X × Addr) (d : Bool) =>
    if d::z.2 = w z.1 then (f z.1 (d::z.2),([] : Addr)) else (z.1,d::z.2)
  have oneStep (z : X × Addr) (i : Bool) : read (step z i) = f z.1 (i::z.2) := by
    dsimp only [step]
    split
    · exact (r _).1
    · rfl
  let v := sprout (x,([] : Addr)) (fun _ => step)
  let t := read ∘ v
  refine ⟨t,⟨(r x).1,fun a i => ?_⟩,fun a => (v a).2 = [],rfl,?_⟩
  · change e i (read (v a)) (read (step (v a) i))
    rw [oneStep]; exact (r _).2 _ _
  intro a ha ne
  have start : v a = (t a,[]) := by
    refine Prod.ext ?_ ha
    change (v a).1 = f (v a).1 (v a).2
    rw [ha,(r _).1]
  have short (u : Addr) (h : u.length < (w (t a)).length) : v (u ++ a) = (t a,u) := by
    induction u with
    | nil => exact start
    | cons d u ih =>
      change step (v (u ++ a)) d = _
      rw [ih (by simp only [List.length_cons] at h; omega)]
      have diff : d::u ≠ w (t a) := fun z => (Nat.ne_of_lt h) (congrArg List.length z)
      simp [step,diff]
  generalize k : w (t a) = u at *
  cases u with
  | nil => contradiction
  | cons d u =>
    have g : v ((d::u) ++ a) = (f (t a) (d::u),[]) := by
      change step (v (u ++ a)) d = _
      rw [short u (by simp)]
      simp [step,k]
    exact ⟨congrArg Prod.snd g,by change read (v ((d::u) ++ a)) = _; rw [g]; exact (r _).1⟩

theorem raw_induction {D : Board J → Prop} (m : FullEdges e) (a : Entire e l D x)
    (P : X → Prop)
    (step : ∀ y, (∀ t, Resolution e y t → ∀ u, branchAt l y u → P (t u)) → P y) :
    P x := by
  have pick (y : X) : ∃ t, Resolution e y t ∧ ∃ u, ¬ P y → branchAt l y u ∧ ¬ P (t u) := by
    by_cases h : P y
    · obtain ⟨t,r⟩ := pick_tree m y
      exact ⟨t,r,[],fun k => (k h).elim⟩
    have n := mt (step y) h
    push Not at n
    obtain ⟨t,r,u,k,b⟩ := n
    exact ⟨t,r,u,fun _ => ⟨k,b⟩⟩
  choose f r w g using pick
  obtain ⟨t,k,F,z,p⟩ := steer f r w x
  obtain ⟨v,h⟩ := a t k
  suffices ∀ (q : Term J D) u, render (tags J) q = subtree (l ∘ t) u → F u → P (t u) by
    rw [← k.1]
    exact this v [] (by rw [h]; funext y; simp [subtree]) z
  intro q
  induction q with
  | leaf y =>
    intro u e' _
    by_contra n
    have tag : (tags J).leaf = l (t u) := congrFun e' []
    have v' := (g _ n).1
    rw [branchAt,← tag] at v'
    rcases v' with ⟨e'',_⟩|⟨_,_,e'',_⟩
    · exact Bool.false_ne_true (tag_inj (congrArg Prod.snd e''))
    · exact Bool.false_ne_true (congrArg Prod.fst e'')
  | neg q ih =>
    intro u e' fr
    by_contra n
    have tag : (tags J).neg = l (t u) := congrFun e' []
    obtain ⟨s,bad⟩ := g _ n
    obtain ⟨fresh,next⟩ := p u fr (branch_ne s)
    rw [← next] at bad
    rw [branchAt,← tag] at s
    rcases s with ⟨_,j⟩|⟨_,_,j,_⟩
    · rw [j] at fresh bad
      have body := congrArg (fun v => subtree v [false]) e'
      simp only [render,header,join_children,Bool.false_eq_true,ite_false,descend_twice] at body
      exact bad (ih _ body fresh)
    · exact Bool.false_ne_true (congrArg Prod.fst j)
  | call b G q ih =>
    intro u e' fr
    by_contra n
    have tag : (tags J).game b = l (t u) := congrFun e' []
    obtain ⟨s,bad⟩ := g _ n
    obtain ⟨fresh,next⟩ := p u fr (branch_ne s)
    rw [← next] at bad
    rw [branchAt,← tag] at s
    rcases s with ⟨j,_⟩|⟨_,v,_,j⟩
    · exact Bool.false_ne_true (congrArg Prod.fst j.symm)
    rw [j] at fresh bad
    have body := congrArg (fun v => subtree v [false]) e'
    simp only [render,header,join_children,Bool.false_eq_true,ite_false,descend_twice] at body
    have side := congrArg (fun t => subtree t (true::slot v)) body
    simp only [encode_side,termLayout,descend_twice] at side
    exact bad (ih v _ (by rw [List.append_assoc]; exact side) fresh)

end SerialProof
end Index
