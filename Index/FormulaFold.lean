module
public import Index.FormulaTruth
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

-- Fold a constructor tree by decoding both numerical fields at each level.
-- The action ignores unused recursive results (for instance both at an atom).
abbrev Action := Token → ℕ → ℕ → ℕ
def actionArgs (i : ℕ) :=
  let t : Token := unpackN i
  [t.2.1,t.2.2]

def reduceCode (f : Action) (k i : ℕ) :=
  descend 0 (fun (_ : ℕ) => actionArgs)
    (fun _ j r => f (unpackN j) (r[0]?.getD 0) (r[1]?.getD 0)) 0 k i

def compute (f : Action) (i : ℕ) := reduceCode f (i+1) i

def RecursiveAction (f : Action) :=
  Primrec (fun z : Token × ℕ × ℕ => f z.1 z.2.1 z.2.2)

theorem compute_rec {f : Action} (h : RecursiveAction f) : Primrec (compute f) := by
  have a : Primrec₂ (fun (_ : ℕ) => actionArgs) := by
    unfold Primrec₂ actionArgs
    dsimp only
    routine
  have s : Primrec (fun z : ℕ × ℕ × List ℕ =>
      f (unpackN z.2.1) (z.2.2[0]?.getD 0) (z.2.2[1]?.getD 0)) :=
    Primrec.comp h ((unpackP (fstP .snd)).pair ((fallbackP (getP (sndP .snd) (.const 0)) (.const 0)).pair
      (fallbackP (getP (sndP .snd) (.const 1)) (.const 0))))
  exact (descend_rec 0 (step := fun _ j r => f (unpackN j) (r[0]?.getD 0) (r[1]?.getD 0)) a s).comp ((Primrec.const 0).pair ((addP .id (.const 1)).pair .id))

theorem reduce_step (f : Action) (k j a b : ℕ) :
    reduceCode f (k+1) (node j a b) = f (j,a,b) (reduceCode f k a) (reduceCode f k b) := by
  unfold reduceCode
  rw [descend]
  simp only [actionArgs,unpack_node]
  rfl

structure Algebra where
  atom : ℕ → ℕ
  var : ℕ → ℕ
  conj : ℕ → ℕ → ℕ
  disj : ℕ → ℕ → ℕ
  dia : ℕ → ℕ
  box : ℕ → ℕ
  bind : ℕ → ℕ → ℕ

def action (a : Algebra) : Action := fun t x y =>
  bif decide (t.1 = 0) then a.atom t.2.1
  else bif decide (t.1 = 1) then a.var t.2.1
  else bif decide (t.1 = 2) then a.conj x y
  else bif decide (t.1 = 3) then a.disj x y
  else bif decide (t.1 = 4) then a.dia x
  else bif decide (t.1 = 5) then a.box x
  else a.bind t.2.1 y

def fold (al : Listing A) (a : Algebra) : {V : Type} → (V → ℕ) → Mu J Unit A V → ℕ
  | _,_,.atom f => a.atom (letterId (listBits al) f)
  | _,e,.var v => a.var (e v)
  | _,e,.conj p q => a.conj (fold al a e p) (fold al a e q)
  | _,e,.disj p q => a.disj (fold al a e p) (fold al a e q)
  | _,e,.dia _ p => a.dia (fold al a e p)
  | _,e,.box _ p => a.box (fold al a e p)
  | _,e,.bind c p => a.bind c.val (fold al a (names e) p)

theorem fold_correct (al : Listing A) (R : A → A → Prop) (a : Algebra) (p : Mu J Unit A V)
    (e : V → ℕ) (k : ℕ) (h : (write al R e p).1 < k) :
    reduceCode (action a) k (write al R e p).1 = fold al a e p := by
  induction p generalizing k with
  | atom | var =>
    cases k
    · omega
    · simp [write,ref,literal,leaf,reduce_step,action,fold]
  | conj p q i j | disj p q i j =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 2 (write al R e p).1 (write al R e q).1
      have v := node_size 3 (write al R e p).1 (write al R e q).1
      simp only [write,fork] at h
      simp [write,fork,reduce_step,action,fold,i e k (by omega),j e k (by omega)]
  | dia _ p i | box _ p i =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 4 (write al R e p).1 0
      have v := node_size 5 (write al R e p).1 0
      simp only [write,unary] at h
      simp [write,unary,reduce_step,action,fold,i e k (by omega)]
  | bind c p i =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 6 c.val (write al R (names e) p).1
      simp only [write,capture] at h
      simp [write,capture,reduce_step,action,fold,i (names e) k (by omega)]

theorem compute_exact (al : Listing A) (R : A → A → Prop) (a : Algebra) (p : Mu J Unit A Empty) :
    compute (action a) (number al R p) = fold al a Empty.elim p :=
  fold_correct al R a p _ _ (Nat.lt_succ_self _)

def mass : {V : Type} → Modal J A V → ℕ
  | _, .test _ | _, .ref _ => 1
  | _, .next _ p => mass p + 1
  | _, .fork _ f => mass (f false) + mass (f true) + 1
  | _, .bind _ p => mass p

theorem two_sigma (F : Bool → Type) [∀ j, Fintype (F j)] :
    Fintype.card (Sigma F) = Fintype.card (F false) + Fintype.card (F true) := by
  let e : Sigma F ≃ F false ⊕ F true := {
    toFun := fun z => match z with
      | ⟨false,x⟩ => .inl x
      | ⟨true,x⟩ => .inr x
    invFun := Sum.elim (Sigma.mk false) (Sigma.mk true)
    left_inv := by rintro ⟨(_|_),_⟩ <;> rfl
    right_inv := by rintro (_|_) <;> rfl
  }
  rw [Fintype.card_congr e,Fintype.card_sum]

theorem compile_size (p : Modal J A V) (r : V → Color J) (h : numbered r p) :
    count (compileModal p r h).listing = mass p := by
  induction p with
  | test | ref => rfl
  | next d p i =>
    let _ := (compileModal p r h).finite
    rw [compileModal,mass,← i r h]
    simp only [count_eq,Fintype.card_option]
  | bind c p i =>
    rw [compileModal,mass]
    exact i _ _
  | fork b f i =>
    let _ : ∀ j, Fintype (compileModal (f j) r (h j)).State :=
      fun j => (compileModal (f j) r (h j)).finite
    rw [compileModal,mass,← i false r (h false),← i true r (h true)]
    simp only [SumQ,count_eq,Fintype.card_option,two_sigma]

def cost : Algebra :=
  ⟨fun _ => 1,fun _ => 1,fun x y => x+y+1,fun x y => x+y+1,
    fun x => x+1,fun x => x+1,fun _ x => x⟩

theorem cost_rec : Primrec (compute (action cost)) := by
  apply compute_rec
  unfold RecursiveAction action cost
  dsimp only
  program

theorem controls (al : Listing A) (p : Mu J Unit A V) (e : V → ℕ)
    (r : V → Color J) (h : p.ranked r) :
    (frameCode p r h).all.states.length = fold al cost e p := by
  induction p with
  | atom | var => rfl
  | conj p q i j | disj p q i j =>
    simp only [frameCode,listOption,listSum,List.length_cons,List.length_append,List.length_map,
      fold,cost,i e r h.1,j e r h.2]
  | dia _ p i | box _ p i =>
    simp only [frameCode,listOption,List.length_cons,List.length_map,fold,cost,i e r h]
  | bind c p i =>
    rw [frameCode,fold]
    exact i _ _ _

end SyntaxCode
end Index
