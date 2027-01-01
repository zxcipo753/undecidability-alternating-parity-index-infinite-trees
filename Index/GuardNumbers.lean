module
public import Index.FormulaSynthesis
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 350000
variable {J K : Band} {A V X I : Type}

open Branching
variable {B : Type} (L : Alphabet A) (bl : Listing B) (R : B → B → Prop)

def localNumber : Local B → ℕ
  | .atom f => node 0 (letterId (listBits bl) f) 0
  | .conj p q => node 2 (localNumber p) (localNumber q)
  | .disj p q => node 3 (localNumber p) (localNumber q)
  | .dia p => node 4 (localNumber p) 0
  | .box p => node 5 (localNumber p) 0

theorem local_code (p : Local B) (e : V → ℕ) :
    (write bl R e (p.form (J := J))).1 = localNumber bl p := by
  induction p <;> simp_all [Local.form,write,localNumber,fork,unary,literal,leaf]

def stepCode (d : Bool) (x : ℕ) :=
  node 4 (node 4 (node 2 (localNumber bl (incoming L d)) x) 0) 0

def translation (f : A × B → Bool) : Algebra :=
  ⟨convertAtom listBool (fun g => localNumber bl
     (selectTagTest L.fallback (fun z b => g (f (z.2,b))) 0 L.tags)),
    fun i => node 1 i 0,node 2,node 3,stepCode L bl false,stepCode L bl true,node 6⟩

theorem translation_rec (f : A × B → Bool) :
    Primrec (compute (action (translation L bl f))) := by
  apply compute_rec
  unfold RecursiveAction action translation convertAtom
  dsimp only
  unfold stepCode node
  routine

theorem unmarked_code (p : Mu J Unit Bool V) (e : V → ℕ) :
    (write listUnit Eq e (translate boolTags (onFrame (toTree p)))).1 =
      fold listBool (translation boolTags listUnit Prod.fst) e p := by
  induction p with
  | atom g =>
    simp only [toTree,onFrame,translate,local_code,fold,translation,convert_exact]
  | var => rfl
  | conj p q i j | disj p q i j =>
    simp [toTree,twins,onFrame,translate,write,fork,fold,i e,j e]
    rfl
  | dia _ p i | box _ p i =>
    rw [toTree,onFrame,translate,write,unary,write,unary,write,fork,fold]
    simp only [local_code,i e]
    rfl
  | bind z p i =>
    simp only [toTree,onFrame,translate,write,capture,fold,i (names e)]
    rfl

theorem marked_code (p : Mu J Unit Bool V) (e : V → ℕ) :
    (write listBool (· ≤ ·) e (translate directionTags (bitForm (toTree p)))).1 =
      fold listBool (translation directionTags listBool Prod.snd) e p := by
  induction p with
  | atom g =>
    simp only [toTree,bitForm,translate,local_code,fold,translation,convert_exact]
  | var => rfl
  | conj p q i j | disj p q i j =>
    simp [toTree,twins,bitForm,translate,write,fork,fold,i e,j e]
    rfl
  | dia _ p i | box _ p i =>
    rw [toTree,bitForm,translate,write,unary,write,unary,write,fork,fold]
    simp only [local_code,i e]
    rfl
  | bind z p i =>
    simp only [toTree,bitForm,translate,write,capture,fold,i (names e)]
    rfl

noncomputable def protect (J : Band) (x : ℕ) :=
  node 2 (number bl R (markerGuard J L.tags.length))
    (node 2 (localNumber bl (liveTest L.tags.length))
      (node 2 (number bl R (translate L (serialGuard J))) x))

theorem protect_rec (J : Band) : Primrec (protect L bl R J) := by
  change Primrec (fun x => protect L bl R J x)
  unfold protect node
  routine

theorem protect_code (p : Mu J Bool (A × B) Empty) :
    number bl R (guarded L p) = protect L bl R J (number bl R (translate L p)) := by
  simp only [guarded,unlabel,number,write,fork,local_code,protect]

noncomputable def blankOut (J : Band) (k : ℕ) := protect boolTags listUnit Eq J
  (compute (action (translation boolTags listUnit Prod.fst)) k)

noncomputable def markedOut (J : Band) (k : ℕ) := protect directionTags listBool (· ≤ ·) J
  (compute (action (translation directionTags listBool Prod.snd)) k)

theorem blank_output (J : Band) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, AtBand J i →
      ∃ p : Modal J Bool Empty, number listUnit Eq (Branching.blank p) = f i ∧ numbered Empty.elim p ∧
        ∀ t, meaning t p Empty.elim [] ↔ meaningOf listBool i t := by
  obtain ⟨u,c,g⟩ := tree_output J
  have r : Primrec (blankOut J) := (protect_rec _ _ _ _).comp (translation_rec _ _ _)
  refine ⟨_,r.to_comp.comp c,fun i h => ?_⟩
  obtain ⟨p,e,n,v⟩ := g i h
  refine ⟨_,?_,n,v⟩
  rw [Branching.blank,protect_code,← e,treeNum,blankOut,compute_exact,number,unmarked_code]

theorem marked_output (J : Band) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, AtBand J i →
      ∃ p : Modal J Bool Empty, treeNum (Branching.marked p) = f i ∧ numbered Empty.elim p ∧
        ∀ t, meaning t p Empty.elim [] ↔ meaningOf listBool i t := by
  obtain ⟨u,c,g⟩ := tree_output J
  have r : Primrec (markedOut J) := (protect_rec _ _ _ _).comp (translation_rec _ _ _)
  refine ⟨_,r.to_comp.comp c,fun i h => ?_⟩
  obtain ⟨p,e,n,v⟩ := g i h
  refine ⟨_,?_,n,v⟩
  change number listBool (· ≤ ·) _ = markedOut J (u i)
  rw [Branching.marked,protect_code,← e,treeNum,markedOut,compute_exact,number,marked_code]

end SyntaxCode
end Index
