module
public import Index.Serial
public import Mathlib.Data.Fintype.Sum
@[expose] public section
namespace Index
open scoped Classical
variable {A B X : Type} {J : Band}

-- The direction of a child is part of its incoming tag. The carrier
-- need not be a tree, so finite systems can also be encoded.
structure BinarySystem (A B X : Type) where
  label : X → A × B
  direction : X → Bool
  child : X → Bool → X
  tagged : ∀ x d, direction (child x d) = d

def BinarySystem.frame (T : BinarySystem A B X) : Frame Bool (A × B) X :=
  ⟨T.label,fun d x y => y = T.child x d⟩

def treeSystem (t : Tree (A × B)) : BinarySystem A B Addr :=
  ⟨t,fun u => u.headD false,fun u d => d::u,fun _ _ => rfl⟩

def degreeTwo (M : Frame Unit B X) :=
  ∀ x, ∃ y z, ∀ w, M.edge () x w → w = y ∨ w = z

variable (L : Alphabet A) (T : BinarySystem A B X)
abbrev Coded (L : Alphabet A) (X : Type) := X ⊕ X ⊕ Fin L.tags.length

noncomputable def tagIndex (z : Bool × A) : Fin L.tags.length :=
  Classical.choose (List.mem_iff_get.mp (L.complete z))

theorem tag_valid (z : Bool × A) : L.tags.get (tagIndex L z) = z :=
  Classical.choose_spec (List.mem_iff_get.mp (L.complete z))

def original (x : X) : Coded L X := .inl x
def splitNode (x : X) : Coded L X := .inr (.inl x)
def chainNode (i : Fin L.tags.length) : Coded L X := .inr (.inr i)

noncomputable def markAt (x : X) : Fin L.tags.length :=
  tagIndex L (T.direction x,(T.label x).1)

noncomputable def oneEdge : Coded L X → Coded L X → Prop
  | .inl x, y => y = splitNode L x ∨ y = chainNode L (markAt L T x)
  | .inr (.inl x), y => y = original L (T.child x false) ∨ y = original L (T.child x true)
  | .inr (.inr i), y => ∃ j : Fin L.tags.length, j.val+1 = i.val ∧ y = chainNode L j

noncomputable def encodeFrame (off : B) : Frame Unit B (Coded L X) where
  label := Sum.elim (fun x => (T.label x).2) (fun _ => off)
  edge _ := oneEdge L T

variable (off : B)

theorem encoded_degree : degreeTwo (encodeFrame L T off) := by
  rintro (x|x|i)
  · exact ⟨_,_,fun _ => id⟩
  · exact ⟨_,_,fun _ => id⟩
  · let j : Fin L.tags.length := ⟨i.val-1,by omega⟩
    refine ⟨chainNode L j,chainNode L j,?_⟩
    rintro y ⟨k,h,rfl⟩
    exact Or.inl (congrArg (chainNode L) (show k = j from Fin.ext (by simp only [j]; omega)))

theorem chain_height (i : Fin L.tags.length) (n : ℕ) :
    (heightTest n).holds (encodeFrame L T off) (chainNode L i) ↔ n = i.val := by
  induction n generalizing i with
  | zero =>
    constructor
    · intro h
      by_contra ne
      let j : Fin L.tags.length := ⟨i.val-1,by omega⟩
      exact Bool.false_ne_true (h _ ⟨j,by simp only [j]; omega,rfl⟩)
    · rintro e y ⟨j,h,_⟩
      omega
  | succ n ih =>
    constructor
    · rintro ⟨⟨y,⟨j,h,rfl⟩,p⟩,_⟩
      have := (ih j).mp p
      omega
    · intro e
      let j : Fin L.tags.length := ⟨n,by omega⟩
      refine ⟨⟨_,⟨j,e,rfl⟩,(ih j).mpr rfl⟩,?_⟩
      rintro y ⟨k,h,rfl⟩
      exact (ih k).mpr (by omega)

theorem height_excludes (M : Frame Unit B X) (n k : ℕ) (lt : n < k) (x : X)
    (h : (heightTest n).holds M x) : ¬ (liveTest k).holds M x := by
  induction n generalizing k x with
  | zero =>
    cases k with
    | zero => omega
    | succ k => exact fun ⟨y,t,_⟩ => Bool.false_ne_true (h y t)
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => exact fun ⟨y,t,v⟩ => ih k (by omega) y (h.2 y t) v

theorem forever_live (n : ℕ) (x : X) :
    (liveTest n).holds (encodeFrame L T off) (original L x) ∧
    (liveTest n).holds (encodeFrame L T off) (splitNode L x) := by
  induction n generalizing x with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    exact ⟨⟨_,Or.inl rfl,(ih x).2⟩,⟨_,Or.inl rfl,(ih (T.child x false)).1⟩⟩

theorem only_marker (x : X) (k : ℕ) :
    (Local.dia (heightTest k)).holds (encodeFrame L T off) (original L x) ↔
      k = (markAt L T x).val := by
  constructor
  · rintro ⟨y,rfl|rfl,h⟩
    · exact False.elim (height_excludes _ k (k+1) (by omega) _ h (forever_live L T off _ x).2)
    · exact (chain_height L T off _ _).mp h
  · exact fun e => ⟨_,Or.inr rfl,(chain_height L T off _ _).mpr e⟩

theorem read_index (M : Frame Unit B X) (x : X) (f : Bool × A)
    (k : ℕ) (l : List (Bool × A)) (i : Fin l.length)
    (h : ∀ n, (Local.dia (heightTest n)).holds M x ↔ n = k+i.val) :
    readTag M x f k l = l.get i := by
  induction l generalizing k with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
    rw [readTag]
    cases i using Fin.cases with
    | zero => rw [ite_eq_left ((h k).mpr rfl)]; rfl
    | succ i =>
      rw [ite_eq_right (fun t => by have := (h _).mp t; simp at this)]
      exact ih (k+1) i (fun n => (h n).trans (by simp only [Fin.val_succ]; omega))

theorem read_original (x : X) :
    readTag (encodeFrame L T off) (original L x) L.fallback 0 L.tags =
      (T.direction x,(T.label x).1) := by
  refine (read_index _ _ _ _ _ (markAt L T x) ?_).trans (tag_valid L _)
  intro n
  rw [Nat.zero_add]
  exact only_marker L T off x n

theorem incoming_child (x : X) (d : Bool) :
    (incoming L d).holds (encodeFrame L T off) (original L x) ↔ T.direction x = d := by
  rw [incoming,Local.holds,select_tag_exact,read_original,decide_eq_true_eq]
  exact and_iff_right (forever_live L T off _ x).1

theorem decoded_children (x : X) (d : Bool) (y : Coded L X) :
    (decodeFrame L (encodeFrame L T off)).edge d (original L x) y ↔
      y = original L (T.child x d) := by
  constructor
  · rintro ⟨z,rfl|rfl,t,h⟩
    · rcases t with rfl|rfl
      · have e := (incoming_child L T off _ _).mp h
        rw [T.tagged] at e
        rw [e]
      · have e := (incoming_child L T off _ _).mp h
        rw [T.tagged] at e
        rw [e]
    · obtain ⟨k,_,rfl⟩ := t
      exact False.elim (height_excludes _ _ _ k.isLt _
        ((chain_height L T off k _).mpr rfl) h.1)
  · rintro rfl
    refine ⟨splitNode L x,Or.inl rfl,?_,(incoming_child L T off _ _).mpr (T.tagged _ _)⟩
    cases d
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem recover_binary :
    Bisim T.frame (decodeFrame L (encodeFrame L T off)) (fun x y => original L x = y) := by
  constructor
  · rintro x _ rfl
    change T.label x = ((readTag _ _ _ _ _).2,(T.label x).2)
    rw [read_original]
  · rintro x _ rfl d u rfl
    exact ⟨_,(decoded_children L T off _ _ _).mpr rfl,rfl⟩
  · rintro x _ rfl d v e
    exact ⟨_,rfl,((decoded_children L T off _ _ _).mp e).symm⟩

theorem binary_roundtrip (p : Mu J Bool (A × B) Empty) (x : X) :
    interp (encodeFrame L T off) (unlabel L p) Empty.elim (original L x) ↔
    interp T.frame p Empty.elim x := by
  rw [unlabel_exact]
  have guard : (serialBody (decodeFrame L (encodeFrame L T off))).gfp (original L x) := by
    let P := fun y => ∃ a : X, y = original L a
    suffices P ≤ serialBody (decodeFrame L (encodeFrame L T off)) P from
      (serialBody _).le_gfp this _ ⟨x,rfl⟩
    rintro _ ⟨a,rfl⟩
    exact ⟨⟨⟨_,(decoded_children L T off a false _).mpr rfl⟩,
      ⟨_,(decoded_children L T off a true _).mpr rfl⟩⟩,
      fun _ e => ⟨_,(decoded_children L T off a false _).mp e⟩,
      fun _ e => ⟨_,(decoded_children L T off a true _).mp e⟩⟩
  rw [and_iff_right (forever_live L T off _ x).1,and_iff_right guard]
  exact (bisim_closed (recover_binary L T off) p (x := x) rfl).symm

end Index
