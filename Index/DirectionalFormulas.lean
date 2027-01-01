module
public import Index.LetterNumbers
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

-- In the intermediate ordered-tree syntax the two unary codes denote
-- next-left and next-right. The final one-relation codes have their usual
-- diamond and box semantics throughout.
def toTree : {V : Type} → Mu J Unit A V → Modal J A V
  | _,.atom f => .test f
  | _,.var v => .ref v
  | _,.conj p q => twins false (toTree p) (toTree q)
  | _,.disj p q => twins true (toTree p) (toTree q)
  | _,.dia _ p => .next false (toTree p)
  | _,.box _ p => .next true (toTree p)
  | _,.bind c p => .bind c (toTree p)

def ofTree : {V : Type} → Modal J A V → Mu J Unit A V
  | _,.test f => .atom f
  | _,.ref v => .var v
  | _,.fork false f => .conj (ofTree (f false)) (ofTree (f true))
  | _,.fork true f => .disj (ofTree (f false)) (ofTree (f true))
  | _,.next false p => .dia () (ofTree p)
  | _,.next true p => .box () (ofTree p)
  | _,.bind c p => .bind c (ofTree p)

theorem roundtrip (p : Modal J A V) : toTree (ofTree p) = p := by
  induction p with
  | test | ref => rfl
  | next d p i => cases d <;> simp [toTree,ofTree,i]
  | bind _ _ i => simp [toTree,ofTree,i]
  | fork b f i =>
    cases b <;> simp only [toTree,ofTree,twins,i]
    all_goals congr 1; funext x; cases x <;> rfl

theorem tree_free (p : Mu J Unit A V) (v : V) : uses (toTree p) v ↔ p.free v := by
  induction p <;> simp_all [toTree,Mu.free,uses,twins,Bool.exists_bool]

theorem tree_number (p : Mu J Unit A V) (r : V → Color J) :
    numbered r (toTree p) ↔ p.ranked r := by
  induction p <;> simp_all [toTree,Mu.ranked,numbered,twins,tree_free,Bool.forall_bool]

theorem tree_size (al : Listing A) (p : Mu J Unit A V) (e : V → ℕ) :
    mass (toTree p) = fold al cost e p := by
  induction p with
  | atom | var => rfl
  | dia _ p i | box _ p i => exact congrArg (· + 1) (i e)
  | bind _ p i => exact i _
  | conj p q i j | disj p q i j =>
    rw [toTree,mass_twins,fold,i e,j e]
    rfl

def ordered (t : Tree A) : Frame Bool A Addr := ⟨t,fun d x y => y = d::x⟩

theorem tree_interp (p : Mu J Unit A V) (t : Tree A) (e : Env V) :
    interp (ordered t) (relabel false true p) e = meaning t (toTree p) e := by
  induction p with
  | atom | var => rfl
  | dia _ p i =>
    funext u
    apply propext
    change (∃ v, v = false::u ∧ interp (ordered t) (relabel false true p) e v) ↔ _
    rw [i,exists_eq_left]
    rfl
  | box _ p i =>
    funext u
    apply propext
    change (∀ v, v = true::u → interp (ordered t) (relabel false true p) e v) ↔ _
    rw [i,forall_eq]
    rfl
  | bind c p i =>
    change muFix (EvenP (color J c)) (bindMap (interp (ordered t) (relabel false true p)) e) =
      muFix _ (bindBody (meaning t (toTree p)) e)
    exact congrArg (muFix _) (OrderHom.ext _ _ (funext (fun z => i (extendEnv e z))))
  | conj p q i j | disj p q i j =>
    funext u
    apply propext
    rw [toTree]
    first
    | rw [twins_and,← i,← j]; rfl
    | rw [twins_or,← i,← j]; rfl

def arrows (g : Graph) (d : Bool) := (List.range (g.1+1)).map (fun i => (i,nextId g i d))

theorem arrows_spec (g : Graph) (d : Bool) (x y : World g) :
    (x.val,y.val) ∈ arrows g d ↔ y = nextWorld g x d := by
  simp [arrows,Nat.le_of_lt_succ x.isLt,nextWorld,Fin.ext_iff,eq_comm]

def directionalEval (lo : ℕ) (k : ℕ) (g : Graph) :=
  evaluateAt lo (g.1+1,facts listBool false (g.1+1) g.2.2.2,arrows g false,arrows g true)
    k (g.2.1 % (g.1+1))

theorem directional_rec (lo : ℕ) : Primrec₂ (directionalEval lo) := by
  have b (d : Bool) : Primrec (fun g => arrows g d) := by
    unfold arrows nextId
    program
  have m : Primrec (fun g : Graph =>
      (g.1+1,facts listBool false (g.1+1) g.2.2.2,arrows g false,arrows g true)) :=
    (addP .fst (.const 1)).pair (((facts_rec _ _).comp (addP .fst (.const 1))
      (sndP (sndP .snd))).pair ((b false).pair (b true)))
  exact ((evaluate_rec lo).comp ((m.comp .snd).pair (Primrec.fst.pair
    (modP (fstP (sndP .snd)) (addP (fstP .snd) (.const 1)))))).to₂

theorem directional_spec (p : Mu J Unit Bool Empty) (g : Graph) :
    directionalEval J.lo (number listBool (· ≤ ·) p) g = true ↔
      meaning (unfoldGraph listBool false g) (toTree p) Empty.elim [] := by
  let M : Frame Bool Bool (World g) := ⟨Effective.label listBool false g,fun d x y => y = nextWorld g x d⟩
  let path := sprout (firstWorld g) (fun _ => nextWorld g)
  have bis : Bisim (ordered (unfoldGraph listBool false g)) M (fun x y => y = path x) := by
    constructor
    · rintro x _ rfl; rfl
    · rintro x _ rfl d _ rfl; exact ⟨_,rfl,rfl⟩
    · rintro x _ rfl d _ rfl; exact ⟨_,rfl,rfl⟩
  rw [← tree_interp, bisim_closed bis _ (y := firstWorld g) rfl]
  exact evaluate_correct listBool (· ≤ ·) M false true _ _ _ (facts_spec listBool false g.2.2.2)
    (arrows_spec g false) (arrows_spec g true) p (firstWorld g)

end SyntaxCode
end Index
