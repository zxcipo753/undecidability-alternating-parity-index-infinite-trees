module
public import Index.Kripke
@[expose] public section
namespace Index
open scoped Classical
variable {A B X V : Type} {J : Band}

-- Finite formulas used as local tests by the translation.
inductive Local (B : Type) where
  | atom (p : B → Bool)
  | conj (p q : Local B)
  | disj (p q : Local B)
  | dia (p : Local B)
  | box (p : Local B)

def Local.holds (M : Frame Unit B X) : Local B → X → Prop
  | .atom p, x => p (M.label x)
  | .conj p q, x => p.holds M x ∧ q.holds M x
  | .disj p q, x => p.holds M x ∨ q.holds M x
  | .dia p, x => ∃ y, M.edge () x y ∧ p.holds M y
  | .box p, x => ∀ y, M.edge () x y → p.holds M y

def Local.form : Local B → Mu J Unit B V
  | .atom p => .atom p
  | .conj p q => .conj p.form q.form
  | .disj p q => .disj p.form q.form
  | .dia p => .dia () p.form
  | .box p => .box () p.form

def Local.neg : Local B → Local B
  | .atom p => .atom (fun b => !(p b))
  | .conj p q => .disj p.neg q.neg
  | .disj p q => .conj p.neg q.neg
  | .dia p => .box p.neg
  | .box p => .dia p.neg

theorem local_neg (M : Frame Unit B X) (p : Local B) (x : X) :
    p.neg.holds M x ↔ ¬ p.holds M x := by
  induction p generalizing x with
  | atom f => simp [Local.neg,Local.holds]
  | conj p q i j => simp only [Local.neg,Local.holds,i,j]; tauto
  | disj p q i j => simp only [Local.neg,Local.holds,i,j]; tauto
  | dia p i => simp [Local.neg,Local.holds,i]
  | box p i => simp [Local.neg,Local.holds,i]

theorem local_form_exact (M : Frame Unit B X) (p : Local B) (e : Valuation V X) (x : X) :
    interp M (J := J) p.form e x ↔ p.holds M x := by
  induction p generalizing x with
  | atom => rfl
  | conj p q i j => exact and_congr (i x) (j x)
  | disj p q i j => exact or_congr (i x) (j x)
  | dia p i => exact exists_congr (fun y => and_congr_right (fun _ => i y))
  | box p i => exact forall_congr' (fun y => imp_congr_right (fun _ => i y))

theorem local_free (p : Local B) (v : V) : ¬ (p.form (J := J)).free v := by
  induction p <;> simp_all [Local.form,Mu.free]

theorem local_ranked (p : Local B) (r : V → Color J) : p.form.ranked r := by
  induction p <;> simp_all [Local.form,Mu.ranked]

def heightTest : ℕ → Local B
  | 0 => .box (.atom (fun _ => false))
  | n+1 => .conj (.dia (heightTest n)) (.box (heightTest n))

def liveTest : ℕ → Local B
  | 0 => .atom (fun _ => true)
  | n+1 => .dia (liveTest n)

structure Alphabet (A : Type) where
  tags : List (Bool × A)
  fallback : Bool × A
  complete : ∀ z, z ∈ tags

def branchTest (p q s : Local B) : Local B := .disj (.conj p q) (.conj p.neg s)

noncomputable def readTag (M : Frame Unit B X) (x : X) (d : Bool × A) :
    ℕ → List (Bool × A) → Bool × A
  | _, [] => d
  | k, a::l => if (Local.dia (heightTest k)).holds M x then a else readTag M x d (k+1) l

def selectTagTest (d : Bool × A) (f : (Bool × A) → B → Bool) :
    ℕ → List (Bool × A) → Local B
  | _, [] => .atom (f d)
  | k, a::l => branchTest (.dia (heightTest k)) (.atom (f a)) (selectTagTest d f (k+1) l)

theorem select_tag_exact (M : Frame Unit B X) (x : X) (d : Bool × A)
    (f : (Bool × A) → B → Bool) (k : ℕ) (l : List (Bool × A)) :
    (selectTagTest d f k l).holds M x ↔ f (readTag M x d k l) (M.label x) := by
  induction l generalizing k with
  | nil => rfl
  | cons a l i =>
    rw [selectTagTest,readTag]
    unfold branchTest
    rw [Local.holds,Local.holds,Local.holds,Local.holds,local_neg,i]
    split <;> simp_all

def incoming (L : Alphabet A) (d : Bool) : Local B :=
  .conj (liveTest L.tags.length)
    (selectTagTest L.fallback (fun z _ => decide (z.1 = d)) 0 L.tags)

noncomputable def decodeFrame (L : Alphabet A) (M : Frame Unit B X) : Frame Bool (A × B) X where
  label x := ((readTag M x L.fallback 0 L.tags).2,M.label x)
  edge d x y := ∃ z, M.edge () x z ∧ M.edge () z y ∧ (incoming L d).holds M y

def translate (L : Alphabet A) :
    {V : Type} → Mu J Bool (A × B) V → Mu J Unit B V
  | _, .atom p => (selectTagTest L.fallback (fun z b => p (z.2,b)) 0 L.tags).form
  | _, .var v => .var v
  | _, .conj p q => .conj (translate L p) (translate L q)
  | _, .disj p q => .disj (translate L p) (translate L q)
  | _, .dia d p => .dia () (.dia () (.conj (incoming L d).form (translate L p)))
  | _, .box d p => .box () (.box () (.disj (incoming L d).neg.form (translate L p)))
  | _, .bind c p => .bind c (translate L p)

theorem translate_free (L : Alphabet A) (p : Mu J Bool (A × B) V) (v : V) :
    (translate L p).free v ↔ p.free v := by
  induction p <;> simp_all only [translate,Mu.free,local_free,false_or]

theorem translate_ranked (L : Alphabet A) (p : Mu J Bool (A × B) V) (r : V → Color J) :
    (translate L p).ranked r ↔ p.ranked r := by
  induction p <;> simp_all only [translate,Mu.ranked,local_ranked,true_and,translate_free]

theorem translate_exact (L : Alphabet A) (M : Frame Unit B X)
    (p : Mu J Bool (A × B) V) (e : Valuation V X) :
    interp M (translate L p) e = interp (decodeFrame L M) p e := by
  induction p with
  | atom f =>
    funext x
    exact propext ((local_form_exact (J := J) M _ e x).trans (select_tag_exact M x L.fallback
      (fun z b => f (z.2,b)) 0 L.tags))
  | var => rfl
  | conj p q i j | disj p q i j =>
    simp only [translate,interp,OrderHom.coe_mk,i,j]
    rfl
  | dia d p i =>
    funext x
    apply propext
    simp only [translate,interp,OrderHom.coe_mk,i,local_form_exact]
    constructor
    · rintro ⟨z,a,y,b,c,h⟩
      exact ⟨y,⟨z,a,b,c⟩,h⟩
    · rintro ⟨y,⟨z,a,b,c⟩,h⟩
      exact ⟨z,a,y,b,c,h⟩
  | box d p i =>
    funext x
    apply propext
    simp only [translate,interp,OrderHom.coe_mk,i,local_form_exact,local_neg]
    constructor
    · rintro h y ⟨z,a,b,c⟩
      exact (h z a y b).resolve_left (not_not.mpr c)
    · intro h z a y b
      exact or_iff_not_imp_left.mpr (fun c => h y ⟨z,a,b,not_not.mp c⟩)
  | bind c p i =>
    simp only [translate,interp]
    exact congrArg (muFix _) (OrderHom.ext _ _ (funext (fun w => i (extendEnv e w))))

end Index
