module
public import Index.FrameScalar
public import Index.OneLetter
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {D V W : Type}
abbrev Form (J : Band) (D A V : Type) := Mu J D A V

def liftVar {V W : Type} (f : V → W) : Mu J D A V → Mu J D A W
  | .atom p => .atom p
  | .var v => .var (f v)
  | .conj p q => .conj (liftVar f p) (liftVar f q)
  | .disj p q => .disj (liftVar f p) (liftVar f q)
  | .dia d p => .dia d (liftVar f p)
  | .box d p => .box d (liftVar f p)
  | .bind c p => .bind c (liftVar (Option.map f) p)

theorem lift_free (p : Mu J D A V) (f : V → W) (w : W)
    (u : (liftVar f p).free w) : ∃ v, p.free v ∧ f v = w := by
  induction p generalizing W with
  | atom => exact False.elim u
  | var v => exact ⟨v,rfl,u⟩
  | dia _ _ i | box _ _ i => exact i f w u
  | conj _ _ i j | disj _ _ i j =>
    rcases u with a|a
    · obtain ⟨v,h,k⟩ := i f w a
      exact ⟨v,Or.inl h,k⟩
    · obtain ⟨v,h,k⟩ := j f w a
      exact ⟨v,Or.inr h,k⟩
  | bind _ _ i =>
    obtain ⟨_|v,h,e⟩ := i (Option.map f) (some w) u
    · contradiction
    · exact ⟨v,h,Option.some.inj e⟩

def Ready (r : V → Color J) (R : A → A → Prop) (p : Mu J D A V) :=
  p.ranked r ∧ p.positive R

theorem lift_ready {R : A → A → Prop} (p : Mu J D A V) (f : V → W)
    (r : V → Color J) (s : W → Color J) (h : Ready r R p) (m : ∀ v, r v ≤ s (f v)) :
    Ready s R (liftVar f p) := by
  induction p generalizing W with
  | atom | var => exact h
  | dia _ _ i | box _ _ i => exact i f r s h m
  | conj _ _ i j | disj _ _ i j =>
    obtain ⟨a,b⟩ := i f r s ⟨h.1.1,h.2.1⟩ m
    obtain ⟨c,d⟩ := j f r s ⟨h.1.2,h.2.2⟩ m
    exact ⟨⟨a,c⟩,b,d⟩
  | bind c p i =>
    have t : ∀ v, extendEnv r c v ≤ extendEnv s c (Option.map f v) := by
      rintro (_|v)
      · exact le_rfl
      · exact m v
    obtain ⟨a,b⟩ := i _ _ _ ⟨h.1.2,h.2⟩ t
    refine ⟨⟨?_,a⟩,b⟩
    intro w u
    obtain ⟨v,k,e⟩ := lift_free (.bind c p) f w u
    exact e ▸ (h.1.1 _ k).trans (m v)

theorem lift_interp (M : Frame D A X) (p : Mu J D A V) (f : V → W) (e : Valuation W X) :
    interp M (liftVar f p) e = interp M p (e ∘ f) := by
  induction p generalizing W with
  | atom | var => rfl
  | dia _ _ i | box _ _ i => simp only [liftVar,interp,OrderHom.coe_mk,i]; rfl
  | conj _ _ i j | disj _ _ i j => simp only [liftVar,interp,OrderHom.coe_mk,i,j]; rfl
  | bind c p i =>
    simp only [liftVar,interp]
    apply congrArg (muFix _)
    apply OrderHom.ext
    funext U
    change interp M (liftVar (Option.map f) p) (extendEnv e U) = interp M p (extendEnv (e ∘ f) U)
    rw [i]
    apply congrArg (fun env => interp M p env)
    funext v
    cases v <;> rfl

-- A step may use any fixed finite sequence of modalities. Its numerical
-- priority is charged only once, on the transition to the next control.
structure Scheme (J : Band) (D A Q : Type) where
  step : {X : Type} → Frame D A X → X → Q → (Port J Q → Preds X) → Prop
  mono : ∀ {X : Type} (M : Frame D A X) x q P T,
    (∀ a y, P a y → T a y) → step M x q P → step M x q T

variable (B : Scheme J D A Q) (R : A → A → Prop)

def Printable :=
  ∀ (V : Type) (r : V → Color J) (H : Port J Q → Mu J D A V),
    (∀ a, Ready r R (H a)) → ∃ F : Q → Mu J D A V,
      (∀ q, Ready r R (F q)) ∧ ∀ (X : Type) (M : Frame D A X) e x q,
        interp M (F q) e x ↔ B.step M x q (fun a => interp M (H a) e)

def running (M : Frame D A X) (S : Finset (Port J Q)) (h : Port J Q → Preds X) :
    Arena (X × Q) where
  step z P := B.step M z.1 z.2 fun a y =>
    if a ∈ S then P (color J a.1) (y,a.2) else h a y
  mono _ _ _ m := B.mono _ _ _ _ _ (by intro a y; split; exact m _ _; exact id)

theorem running_bound (M : Frame D A X) (S : Finset (Port J Q))
    (h : Port J Q → Preds X) {n : ℕ} (top : ∀ a ∈ S, color J a.1 < n) :
    Bounded (running B M S h) n := by
  intro _ _ _ m
  apply B.mono
  intro a y
  split
  next p => exact m _ (top a p) _
  next => exact id

theorem running_mask (M : Frame D A X) (S : Finset (Port J Q)) (a : Port J Q) (p : a ∈ S)
    (h : Port J Q → Preds X) (U : Preds X) :
    running B M (S.erase a) (fun z => if z = a then U else h z) =
      mask (running B M S h) (color J a.1) a.2 U := by
  unfold running mask
  congr 1
  funext x P
  apply congrArg
  funext z y
  have eq : (color J z.1 = color J a.1 ∧ z.2 = a.2) ↔ z = a := by
    simp [color,Prod.ext_iff,Fin.val_inj]
  by_cases u : z = a
  · simp [u,p]
  · simp [Finset.mem_erase,eq,u]

noncomputable def change (a : Port J Q) (p : Mu J D A V) (H : Port J Q → Mu J D A V) :=
  fun z => if z = a then p else H z

theorem change_eval (M : Frame D A X) (a : Port J Q) (p : Mu J D A V)
    (H : Port J Q → Mu J D A V) (e : Valuation V X) :
    (fun z => interp M (change a p H z) e) =
      (fun z => if z = a then interp M p e else interp M (H z) e) := by
  funext z
  unfold change
  split <;> rfl

theorem solve_scheme (ok : Printable B R) (S : Finset (Port J Q))
    (r : V → Color J) (H : Port J Q → Mu J D A V) (n : ∀ a, Ready r R (H a))
    (bound : ∀ z ∈ S, ∀ v, z.1 ≤ r v) :
    ∃ F : Q → Mu J D A V, (∀ q, Ready r R (F q)) ∧
      ∀ (X : Type) (M : Frame D A X) e x q, interp M (F q) e x ↔
        Win (running B M S (fun a => interp M (H a) e)) true (x,q) := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with l|l
    · subst S
      obtain ⟨F,m,v⟩ := ok _ r H n
      refine ⟨F,m,fun X M e x q => ?_⟩
      rw [v,one_step (running_bound B M ∅ _ (n := 0) (by simp))]
      simp only [running,Finset.notMem_empty,ite_false]
    obtain ⟨a,mem,hi⟩ := largest_port S l
    let K := change a (.var none) (fun z => liftVar some (H z))
    have k : ∀ z, Ready (extendEnv r a.1) R (K z) := by
      intro z
      unfold K change
      split
      · exact ⟨trivial,trivial⟩
      · exact lift_ready _ _ _ _ (n _) (fun _ => le_rfl)
    have l : ∀ z ∈ S.erase a, ∀ v, z.1 ≤ extendEnv r a.1 v := by
      rintro z p (_|v)
      · exact hi z (Finset.mem_erase.mp p).2
      · exact bound z (Finset.mem_erase.mp p).2 _
    have sub := Finset.erase_ssubset mem
    obtain ⟨F,m,v⟩ := ih _ sub _ K k l
    let p := Mu.bind a.1 (F a.2)
    have np : Ready r R p := ⟨⟨fun w _ => bound a mem w,(m a.2).1⟩,(m a.2).2⟩
    have nh : ∀ z, Ready r R (change a p H z) := by
      intro z
      unfold change
      split
      · exact np
      · exact n _
    obtain ⟨T,j,w⟩ := ih _ sub r _ nh (fun z h => bound z (Finset.mem_erase.mp h).2)
    refine ⟨T,j,fun X M e x q => ?_⟩
    let h := fun z => interp M (H z) e
    have top : ∀ z ∈ S, color J z.1 < color J a.1+1 :=
      fun z b => Nat.lt_succ_of_le (Nat.add_le_add_left (hi z b) _)
    obtain ⟨fix,solution⟩ := scalar_exact (running_bound B M S h top) a.2
    have be : bindMap (interp M (F a.2)) e = returnMap (running B M S h) (color J a.1) a.2 := by
      apply OrderHom.ext
      funext U y
      change interp M (F a.2) (extendEnv e U) y = _
      rw [propext (v _ _ _ _ _)]
      have ke : (fun z => interp M (K z) (extendEnv e U)) =
          (fun z => if z = a then U else h z) := by
        unfold K
        rw [change_eval]
        funext z
        split
        · rfl
        · rw [lift_interp]; rfl
      rw [ke,running_mask B M S a mem h U]
      rfl
    have pe : interp M p e = fun y => Win (running B M S h) true (y,a.2) := by
      change muFix _ (bindMap (interp M (F a.2)) e) = _
      rw [be]
      exact fix.symm
    rw [w,change_eval,pe,running_mask B M S a mem h]
    exact solution _

end SerialProof
end Index
