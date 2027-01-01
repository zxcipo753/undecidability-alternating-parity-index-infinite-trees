module
public import Index.SerialPositive
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {D V : Type}

def invert : {V : Type} → Mu (up J) D A V → Mu J D A V
  | _,.atom f => .atom (fun a => !(f a))
  | _,.var v => .var v
  | _,.conj p q => .disj (invert p) (invert q)
  | _,.disj p q => .conj (invert p) (invert q)
  | _,.dia d p => .box d (invert p)
  | _,.box d p => .dia d (invert p)
  | _,.bind c p => .bind c (invert p)

theorem invert_free (p : Mu (up J) D A V) (v : V) : (invert p).free v ↔ p.free v := by
  induction p with
  | atom | var => rfl
  | dia _ _ i | box _ _ i | bind _ _ i => exact i _
  | conj _ _ i j | disj _ _ i j => exact or_congr (i _) (j _)

theorem invert_rank (p : Mu (up J) D A V) (r : V → Color J) (n : p.ranked r) :
    (invert p).ranked r := by
  induction p with
  | atom | var => trivial
  | dia _ _ i | box _ _ i => exact i _ n
  | conj _ _ i j | disj _ _ i j => exact ⟨i _ n.1,j _ n.2⟩
  | bind _ _ i => exact ⟨fun _ v => n.1 _ ((invert_free _ _).mp v),i _ n.2⟩

def opposite (p q : Preds X) := ∀ x, p x ↔ ¬ q x

theorem opposite_symm {p q : Preds X} (h : opposite p q) : opposite q p :=
  fun x => by rw [h]; simp

theorem opposite_least (f g : Preds X →o Preds X)
    (h : ∀ p q, opposite p q → opposite (f p) (g q)) :
    opposite f.lfp g.gfp := by
  have a : f.lfp ≤ (fun x => ¬ g.gfp x) := f.lfp_le
    (fun x t v => (h _ g.gfp (fun _ => Iff.rfl) x).mp t (g.map_gfp.ge x v))
  have b : (fun x => ¬ f.lfp x) ≤ g.gfp := g.le_gfp
    (fun x t => (opposite_symm (h f.lfp _ (opposite_symm (fun _ => Iff.rfl))) x).mpr
      (fun v => t (f.map_lfp.le x v)))
  exact fun x => ⟨a x,fun m => Classical.byContradiction (fun n => m (b x n))⟩

theorem opposite_fix (b : Bool) (f g : Preds X →o Preds X)
    (h : ∀ p q, opposite p q → opposite (f p) (g q)) :
    opposite (muFix b f) (muFix (!b) g) := by
  cases b
  · exact opposite_least f g h
  · exact opposite_symm (opposite_least g f
      (fun p q e => opposite_symm (h q p (opposite_symm e))))

theorem invert_meaning (M : Frame D A X) (p : Mu (up J) D A V) (u v : Valuation V X)
    (h : ∀ i, opposite (u i) (v i)) :
    opposite (interp M (invert p) u) (interp M p v) := by
  induction p with
  | atom f => intro x; change (!(f (M.label x))) = true ↔ ¬ f (M.label x) = true; simp
  | var i => exact h i
  | conj p q i j =>
    intro x
    change (interp M (invert p) u x ∨ interp M (invert q) u x) ↔
      ¬ (interp M p v x ∧ interp M q v x)
    rw [i u v h x,j u v h x]; tauto
  | disj p q i j =>
    intro x
    change (interp M (invert p) u x ∧ interp M (invert q) u x) ↔
      ¬ (interp M p v x ∨ interp M q v x)
    rw [i u v h x,j u v h x]; tauto
  | dia d p i =>
    intro x
    change (∀ y, M.edge d x y → interp M (invert p) u y) ↔ ¬ ∃ y, M.edge d x y ∧ interp M p v y
    simp only [show ∀ y, interp M (invert p) u y ↔ ¬ interp M p v y from i u v h]; push Not; rfl
  | box d p i =>
    intro x
    change (∃ y, M.edge d x y ∧ interp M (invert p) u y) ↔ ¬ ∀ y, M.edge d x y → interp M p v y
    simp only [show ∀ y, interp M (invert p) u y ↔ ¬ interp M p v y from i u v h]; push Not; rfl
  | bind c p i =>
    have t : color (up J) c = color J c + 1 := by simp [up,color,Nat.add_right_comm]
    simp only [invert,interp,OrderHom.coe_mk,t,parity_succ]
    apply opposite_fix
    intro a b z
    apply i (extendEnv u a) (extendEnv v b)
    rintro (_|k)
    · exact z
    · exact h k

theorem invert_closed (M : Frame D A X) (p : Mu (up J) D A Empty) (x : X) :
    interp M (invert p) Empty.elim x ↔ ¬ interp M p Empty.elim x :=
  invert_meaning M p _ _ (fun i => i.elim) x

theorem positive_eq (p : Mu J D (A × Bool) V) : p.positive (varyBit Eq) := by
  induction p with
  | atom => exact fun _ _ h => by rw [Prod.ext h.1 h.2]; exact id
  | var => trivial
  | conj _ _ i j | disj _ _ i j => exact ⟨i,j⟩
  | dia _ _ i | box _ _ i | bind _ _ i => exact i

end SerialProof
end Index
