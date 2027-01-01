module
public import Index.Tape
@[expose] public section
namespace Index
open scoped Classical

variable {X I F : Type}

-- Test all unary operations preserving *both* preorders. The resulting
-- comparison is closed under composition, and contains each input order
-- when membership is monotone for both.
def Preserves (r : X → X → Prop) (f : X → X) :=
  ∀ x y, r x y → r (f x) (f y)

def Observed (r s : X → X → Prop) (L : X → Prop) (x y : X) :=
  ∀ f, Preserves r f → Preserves s f → L (f x) → L (f y)

theorem observed_map {r s : X → X → Prop} {L : X → Prop} {x y : X}
    (h : Observed r s L x y) (g : X → X) (a : Preserves r g) (b : Preserves s g) :
    Observed r s L (g x) (g y) :=
  fun f p q => h (f ∘ g) (fun _ _ e => p _ _ (a _ _ e)) (fun _ _ e => q _ _ (b _ _ e))

-- A simultaneous replacement may involve infinitely many arguments.
-- Group the changed positions by a pair of finite signatures. Within
-- one group it suffices to replace one fixed argument by another.
theorem observed_substitute [Fintype F] {r s : X → X → Prop} {L : X → Prop}
    (rr : ∀ x, r x x) (ss : ∀ x, s x x) (ls : Upper s L)
    (v : X → F) (same : ∀ x y, v x = v y → s x y)
    (op : (I → X) → X)
    (a : ∀ x y, (∀ i, r (x i) (y i)) → r (op x) (op y))
    (b : ∀ x y, (∀ i, s (x i) (y i)) → s (op x) (op y))
    (x y : I → X) (h : ∀ i, Observed r s L (x i) (y i)) :
    Observed r s L (op x) (op y) := by
  let key := fun i => (v (x i),v (y i))
  let mix := fun (S : Finset (F × F)) i => if key i ∈ S then y i else x i
  suffices ∀ S, Observed r s L (op x) (op (mix S)) by
    simpa [mix] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [mix,Observed]
  | @insert k S hk ih =>
    intro f p q e
    have z := ih f p q e
    by_cases u : ∃ i, key i = k
    · obtain ⟨i,rfl⟩ := u
      let g := fun z => op (fun j => if key j = key i then z else mix S j)
      have m : Preserves r g := by
        intro w t d
        apply a
        intro j
        split
        · exact d
        · exact rr _
      have n : Preserves s g := by
        intro w t d
        apply b
        intro j
        split
        · exact d
        · exact ss _
      have left : s (op (mix S)) (g (x i)) := by
        apply b
        intro j
        split
        next eq =>
          simp only [mix,eq,ite_eq_right hk]
          exact same _ _ (congrArg Prod.fst eq)
        next => exact ss _
      have right : s (g (y i)) (op (mix (insert (key i) S))) := by
        apply b
        intro j
        by_cases eq : key j = key i
        · simp only [mix,eq,ite_true,Finset.mem_insert_self]
          exact same _ _ (congrArg Prod.snd eq.symm)
        · simp only [mix,Finset.mem_insert,eq,false_or,ite_false]
          exact ss _
      exact ls _ _ (q _ _ right)
        (observed_map (h i) g m n f p q (ls _ _ (q _ _ left) z))
    · have e' : mix (insert k S) = mix S := by
        funext i
        simp [mix,show key i ≠ k from fun w => u ⟨i,w⟩]
      rw [e']
      exact z

variable {A Q R : Type} {J K : Band} {D S T : Tree A → Prop}

def foreignLE (H : Headers J A) (B : Test K A R) (x y : Term J D) :=
  VectorLE B (render H x) (render H y)

theorem other_header (H : Headers J A) (B : Test K A R) (a : A)
    {x y : Tree A} (h : VectorLE B x y) : VectorLE B (header H a x) (header H a y) := by
  intro q
  unfold header
  rw [join_exact,join_exact]
  apply B.mono
  intro z
  split
  · exact id
  · exact h _

theorem other_call (H : Headers J A) (B : Test K A R) (b : Bool) (g : Board (up J))
    (s t : Tree (Term J D)) (h : ∀ u, foreignLE H B (s u) (t u)) :
    foreignLE H B (.call b g s) (.call b g t) := by
  apply other_header
  intro q
  rw [← collapse_exact,← collapse_exact]
  apply increasing
  rintro ⟨u,r⟩ P
  exact collapse_mono B (termLayout H) (g u,render H (s u)) (g u,render H (t u))
    rfl rfl (h u) r (exits K u P)

theorem two_components [Fintype Q] [Fintype R] (H : Headers J A)
    (B : Test J A Q) (q : Q) (C : Test K A R) (c : R)
    (eq : ∀ t, Accept B q t ↔ Accept C c t)
    (e : Splits H D S T B q) :
    ∃ P : Term J D → Prop, Upper (termLE H B) P ∧ Upper (termLE H B) (fun x => ¬ P x) ∧
      Upper (foreignLE H C) P ∧ Upper (foreignLE H C) (fun x => ¬ P x) ∧
      (∀ x, Signed S T true x → P x) ∧ (∀ x, Signed S T false x → ¬ P x) := by
  let r := termLE (D := D) H B
  let s := foreignLE (D := D) H C
  let L := fun x : Term J D => Accept B q (render H x)
  let d := Observed r s L
  have ls : Upper s L := fun _ _ h t => (eq _).mpr (h c ((eq _).mp t))
  have rle : ∀ x y, r x y → d x y :=
    fun x y h f p _ => p _ _ h q
  have sle : ∀ x y, s x y → d x y :=
    fun x y h f _ p => ls _ _ (p _ _ h)
  let v := fun x : Term J D => fun i => Accept C i (render H x)
  have same : ∀ x y, v x = v y → s x y := by
    intro x y h i
    exact Eq.mp (congrFun h i)
  let sys : Substitutions J (Term J D) := {
    below := d
    refl := fun _ _ _ _ => id
    trans := fun _ _ _ a b f p z t => b f p z (a f p z t)
    sign := Signed S T
    apart := by
      intro x y a b
      rintro (h|h)
      · exact Bool.false_ne_true ((e y _ b).mp (h id (fun _ _ => id) (fun _ _ => id)
          ((e x _ a).mpr rfl)))
      · have m : Preserves r Term.neg := fun _ _ k => header_mono H _ k
        have n : Preserves s Term.neg := fun _ _ k => other_header H C _ k
        exact Bool.false_ne_true ((e _ _ (neg_sign a)).mp (h Term.neg m n
          ((e _ _ (neg_sign b)).mpr rfl)))
    node := Term.call
    monotone := fun i g => observed_substitute (r := r) (fun _ _ => id)
      (fun _ _ => id) ls v same (Term.call i g) (call_mono H B i g) (other_call H C i g)
    forced := fixed_sign
    marked := marked_sign
    constant_test := fun i x P u => constant_pull H B i x P (fun a b h => u _ _ (rle a b h)) }
  obtain ⟨P,u,w,a,b⟩ := components sys
  exact ⟨P,fun x y h => u _ _ (rle x y h),fun x y h => w _ _ (rle x y h),
    fun x y h => u _ _ (sle x y h),fun x y h => w _ _ (sle x y h),a,b⟩

end Index
