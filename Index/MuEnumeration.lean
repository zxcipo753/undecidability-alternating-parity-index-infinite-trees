module
public import Index.MuCodes
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 1200000
variable {J : Band} {A V : Type}

variable (al : Listing A) (R : A → A → Prop)

noncomputable def grow (J : Band) (n : ℕ) (l : List Entry) :=
  l ++ ((listBits al).states.map (literal al R) ++
   ((List.range n).map ref ++
   ((cross l l).flatMap (fun z => [fork 2 z.1 z.2,fork 3 z.1 z.2]) ++
   (l.flatMap (fun p => [unary 4 p,unary 5 p]) ++
    (cross (List.range J.width) l).map (fun z => capture z.1 z.2)))))

noncomputable def stage (J : Band) : ℕ → List Entry :=
  Nat.rec [] (fun n l => grow al R J n l)

theorem grow_rec (J : Band) : Primrec₂ (grow al R J) := by
  change Primrec (fun x : ℕ × List Entry => grow al R J x.1 x.2)
  unfold grow ref fork unary capture node
  routine

theorem stage_rec (J : Band) : Primrec (stage al R J) := by
  have h : Primrec₂ (fun (_ : ℕ) (z : ℕ × List Entry) => grow al R J z.1 z.2) :=
    ((grow_rec al R J).comp (fstP .snd) (sndP .snd)).to₂
  exact (Primrec.nat_rec (.const []) h).comp .id .id

theorem stage_step (n : ℕ) (s : Entry) :
    s ∈ stage al R J (n+1) ↔
      let l := stage al R J n
      s ∈ l ∨ (∃ f, literal al R f = s) ∨ (∃ i < n, ref i = s) ∨
      (∃ a ∈ l, ∃ b ∈ l, s = fork 2 a b ∨ s = fork 3 a b) ∨
      (∃ a ∈ l, s = unary 4 a ∨ s = unary 5 a) ∨
      (∃ i < J.width, ∃ a ∈ l, capture i a = s) := by
  change s ∈ grow al R J n (stage al R J n) ↔ _
  simp only [grow,List.mem_append,List.mem_map,List.mem_range,List.mem_flatMap,Prod.exists,
    mem_cross,List.mem_cons,List.not_mem_nil,or_false,(listBits al).all,true_and]
  simp only [and_assoc,exists_and_left]

theorem stage_lift {n m : ℕ} {s : Entry} (h : s ∈ stage al R J n) (k : n ≤ m) :
    s ∈ stage al R J m := by
  induction k with
  | refl => exact h
  | step _ t => exact (stage_step _ _ _ _).mpr (.inl t)

theorem occurrence (p : Mu J Unit A V) (e : V → ℕ) :
    ∃ n, write al R e p ∈ stage al R J n := by
  induction p with
  | atom f => exact ⟨1,(stage_step _ _ 0 _).mpr (.inr (.inl ⟨f,rfl⟩))⟩
  | var v => exact ⟨_,(stage_step _ _ (e v+1) _).mpr
      (.inr (.inr (.inl ⟨e v,by omega,rfl⟩)))⟩
  | conj p q a b | disj p q a b =>
    obtain ⟨n,u⟩ := a e
    obtain ⟨m,w⟩ := b e
    refine ⟨_,(stage_step _ _ (max n m) _).mpr (.inr (.inr (.inr (.inl
      ⟨_,stage_lift _ _ u (le_max_left _ _),_,stage_lift _ _ w (le_max_right _ _),?_⟩))))⟩
    first | exact .inl rfl | exact .inr rfl
  | dia _ p a | box _ p a =>
    obtain ⟨n,u⟩ := a e
    refine ⟨_,(stage_step _ _ n _).mpr (.inr (.inr (.inr (.inr (.inl ⟨_,u,?_⟩)))))⟩
    first | exact .inl rfl | exact .inr rfl
  | bind c p a =>
    obtain ⟨n,u⟩ := a (names e)
    exact ⟨_,(stage_step _ _ n _).mpr (.inr (.inr (.inr (.inr (.inr
      ⟨_,c.isLt,_,u,rfl⟩)))))⟩

theorem reflection (n : ℕ) (s : Entry) (h : s ∈ stage al R J n) (e : V → ℕ)
    (fit : covers e s) : ∃ p : Mu J Unit A V, write al R e p = s := by
  induction n generalizing V s with
  | zero => cases h
  | succ n ih =>
    rcases (stage_step _ _ n _).mp h with
      k|⟨f,rfl⟩|⟨j,_,rfl⟩|⟨a,u,b,t,rfl|rfl⟩|⟨a,u,rfl|rfl⟩|⟨i,l,a,u,rfl⟩
    · exact ih _ k _ fit
    · exact ⟨.atom f,rfl⟩
    · obtain ⟨v,k⟩ := fit (j,0) List.mem_cons_self
      exact ⟨.var v,by simp [write,k]⟩
    · obtain ⟨x,y⟩ := (covers_fork _ _ _ _).mp fit
      obtain ⟨p,rfl⟩ := ih _ u _ x
      obtain ⟨q,rfl⟩ := ih _ t _ y
      exact ⟨.conj p q,rfl⟩
    · obtain ⟨x,y⟩ := (covers_fork _ _ _ _).mp fit
      obtain ⟨p,rfl⟩ := ih _ u _ x
      obtain ⟨q,rfl⟩ := ih _ t _ y
      exact ⟨.disj p q,rfl⟩
    · obtain ⟨p,rfl⟩ := ih _ u e fit
      exact ⟨.dia () p,rfl⟩
    · obtain ⟨p,rfl⟩ := ih _ u e fit
      exact ⟨.box () p,rfl⟩
    · obtain ⟨p,rfl⟩ := ih _ u _ ((covers_bind _ _ _).mp fit)
      exact ⟨.bind ⟨i,l⟩ p,rfl⟩

end SyntaxCode
end Index
