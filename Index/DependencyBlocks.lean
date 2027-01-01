module
public import Index.FrameAlphabet
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
set_option maxHeartbeats 1500000
variable {J K : Band} {A V : Type}

abbrev Depths (V : Type) := V → Bool × ℕ

def extendDepth (v : Bool × ℕ) (b : Bool) := if v.1 = b then v.2 else v.2 + 1

-- A dependency chain can start here, or extend a chain ending
-- at a name that occurs free under this binder.
def endsHere (d : Depths V) (b : Bool) (p : Mu J Unit A (Option V)) (k : ℕ) :=
  k = 1 ∨ ∃ v, p.free (some v) ∧ k = extendDepth (d v) b

def Blocks (n : ℕ) : {V : Type} → Depths V → Mu J Unit A V → Prop
  | _,_,.atom _ | _,_,.var _ => True
  | _,d,.conj p q | _,d,.disj p q => Blocks n d p ∧ Blocks n d q
  | _,d,.dia _ p | _,d,.box _ p => Blocks n d p
  | _,d,.bind c p =>
    let b := EvenP (color J c)
    ∃ k, endsHere d b p k ∧ (∀ j, endsHere d b p j → j ≤ k) ∧ k ≤ n ∧
      Blocks n (extendEnv d (b,k)) p

theorem largest_depth {P : ℕ → Prop} (a : P 1) (n : ℕ) (bound : ∀ k, P k → k ≤ n) :
    ∃ k, P k ∧ ∀ j, P j → j ≤ k := by
  induction n with
  | zero => exact absurd (bound 1 a) (by decide)
  | succ n ih =>
    by_cases h : P (n+1)
    · exact ⟨_,h,bound⟩
    exact ih (fun j x => by have := bound j x; have : j ≠ n+1 := fun e => h (e ▸ x); omega)

def BoundedRanks (d : Depths V) (r : V → Color J) :=
  ∀ v, EvenP (color J (r v)) = (d v).1 ∧ (r v).val + (d v).2 ≤ J.width

theorem ranked_blocks (p : Mu J Unit A V) (r : V → Color J)
    (a : p.ranked r) (d : Depths V) (h : BoundedRanks d r) : Blocks J.width d p := by
  induction p with
  | atom | var => trivial
  | dia _ _ i | box _ _ i => exact i r a d h
  | conj _ _ i j | disj _ _ i j => exact ⟨i r a.1 d h,j r a.2 d h⟩
  | bind c p ih =>
    let b := EvenP (color J c)
    have bound : ∀ k, endsHere d b p k → c.val + k ≤ J.width := by
      rintro _ (rfl|⟨v,u,rfl⟩)
      · exact c.isLt
      have m : c.val ≤ (r v).val := a.1 v u
      obtain ⟨e,k⟩ := h v
      unfold extendDepth
      split
      · omega
      · have w : c.val ≠ (r v).val := fun f => by
          have eq := Fin.ext f
          subst c
          exact absurd e.symm (by assumption)
        omega
    have z := fun k w => (Nat.le_add_left _ _).trans (bound k w)
    obtain ⟨k,t,g⟩ := largest_depth (P := endsHere d b p) (.inl rfl) _ z
    refine ⟨k,t,g,z k t,ih _ a.2 _ ?_⟩
    rintro (_|v)
    · exact ⟨rfl,bound k t⟩
    · exact h v

def Packed (J : Band) (v : Bool × ℕ) (c : Color J) :=
  EvenP (color J c) = v.1 ∧ c.val + v.2 ≤ J.width ∧ J.width ≤ c.val + v.2 + 1

theorem pack_exists (J : Band) {k : ℕ} (b : Bool) (a : 1 ≤ k) (h : k < J.width) :
    ∃ c, Packed J (b,k) c := by
  let c : Color J := ⟨J.width-k,by omega⟩
  by_cases t : EvenP (color J c) = b
  · exact ⟨c,t,by simp only [c]; omega,by simp only [c]; omega⟩
  let y : Color J := ⟨J.width-k-1,by omega⟩
  have e : color J y + 1 = color J c := by simp only [color,c,y]; omega
  rw [← e,parity_succ] at t
  exact ⟨y,by cases b <;> simp_all,by simp only [y]; omega,by simp only [y]; omega⟩

theorem pack_order {v w : Bool × ℕ} {c f : Color J}
    (a : Packed J v c) (b : Packed J w f) (m : extendDepth v w.1 ≤ w.2) : f ≤ c := by
  obtain ⟨x,y,z⟩ := a
  obtain ⟨u,r,_⟩ := b
  unfold extendDepth at m
  change f.val ≤ c.val
  split at m
  · by_contra bad
    have step : color J f = color J c + 1 := by unfold color; omega
    rw [step,parity_succ,x] at u
    exact (Bool.not_eq_self _).mp (u.trans (by symm; assumption))
  · omega

def Identical (p : Mu J Unit A V) (q : Mu K Unit A V) :=
  (∀ v, q.free v ↔ p.free v) ∧ (∀ R, q.positive R ↔ p.positive R) ∧
  (∀ (X : Type) (M : Frame Unit A X), interp M q = interp M p) ∧
    ∀ t, meaning t (toTree q) = meaning t (toTree p)

theorem reassign (p : Mu J Unit A V) (d : Depths V) {n : ℕ} (h : Blocks n d p)
    (lt : n < K.width) (r : V → Color K) (g : ∀ v, Packed K (d v) (r v)) :
    ∃ q : Mu K Unit A V, q.ranked r ∧ Identical p q := by
  induction p with
  | atom f => exact ⟨.atom f,trivial,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ => rfl,fun _ => rfl⟩
  | var v => exact ⟨.var v,trivial,fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ => rfl,fun _ => rfl⟩
  | dia a _ i =>
    obtain ⟨q,k,f,u,e,t⟩ := i _ h r g
    refine ⟨.dia a q,k,f,u,?_,?_⟩; exact fun _ M => by simp only [interp,e]
    intro z
    simp only [toTree,meaning,t]
  | box a _ i =>
    obtain ⟨q,k,f,u,e,t⟩ := i _ h r g
    refine ⟨.box a q,k,f,u,?_,?_⟩; exact fun _ M => by simp only [interp,e]
    intro z
    simp only [toTree,meaning,t]
  | conj _ _ i j =>
    obtain ⟨q,k,f,u,e,t⟩ := i _ h.1 r g
    obtain ⟨q',k',f',u',e',t'⟩ := j _ h.2 r g
    refine ⟨.conj q q',⟨k,k'⟩,fun _ => or_congr (f _) (f' _),
              fun _ => and_congr (u _) (u' _),?_,?_⟩; exact fun _ M => by simp only [interp,e,e']
    intro z
    apply OrderHom.ext
    funext w x
    simp only [toTree,twins,meaning,OrderHom.coe_mk,chooseAt,Bool.forall_bool,Bool.exists_bool,
      Bool.false_eq_true,ite_false,ite_true,t,t']
  | disj _ _ i j =>
    obtain ⟨q,k,f,u,e,t⟩ := i _ h.1 r g
    obtain ⟨q',k',f',u',e',t'⟩ := j _ h.2 r g
    refine ⟨.disj q q',⟨k,k'⟩,fun _ => or_congr (f _) (f' _),
              fun _ => and_congr (u _) (u' _),?_,?_⟩; exact fun _ M => by simp only [interp,e,e']
    intro z
    apply OrderHom.ext
    funext w x
    simp only [toTree,twins,meaning,OrderHom.coe_mk,chooseAt,Bool.forall_bool,Bool.exists_bool,
      Bool.false_eq_true,ite_false,ite_true,t,t']
  | bind c p i =>
    obtain ⟨k,v,u,s,h⟩ := h
    obtain ⟨y,a⟩ := pack_exists K (EvenP (color J c)) (u 1 (.inl rfl)) (s.trans_lt lt)
    have fit : ∀ z, Packed K (extendEnv d (EvenP (color J c),k) z) (extendEnv r y z) := by
      rintro (_|z)
      · exact a
      · exact g z
    obtain ⟨q,k',f,w,e,t⟩ := i _ h _ fit
    have same : EvenP (color K y) = EvenP (color J c) := a.1
    refine ⟨.bind y q,⟨fun z m => pack_order (g z) a (u _ (.inr ⟨z,(f _).mp m,rfl⟩)),k'⟩,
      fun _ => f _,w,fun X M => ?_,fun z => ?_⟩
    · simp only [interp,e,same]
    · simp only [toTree,meaning,t,same]

end SyntaxCode
end Index

