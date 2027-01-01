module
public import Index.Separation
public import Mathlib.Data.Fintype.Pigeonhole
@[expose] public section
namespace Index
open scoped Classical

variable {J : Band} {G Q : Type}

structure Reader (G Q : Type) where
  start : Q
  next : Q → G → Q
  final : Q → Prop

def Reads (B : Reader G Q) (x : List G) := B.final (x.foldl B.next B.start)

def Invariant (W S T : List G → Prop) (R : List G → List G → Prop) (P : List G → Prop) :=
  (∀ x, S x → P x) ∧ (∀ x, T x → ¬ P x) ∧
    ∀ x y, W x → W y → R x y → (P x ↔ P y)

abbrev Sym (G : Type) := (Bool × G) ⊕ (G × G)

def orderSym (x y : Sym G) : Prop :=
  x = y ∨ ∃ a b, y = .inr (a,b) ∧ (x = .inl (false,a) ∨ x = .inl (true,b))

def tagWord (i : Bool) (x : List G) : List (Sym G) := x.map (fun a => .inl (i,a))
def edgeWord (x y : List G) : List (Sym G) := (x.zip y).map Sum.inr

theorem edge_order (x y : List G) (le : x.length = y.length) (i : Bool) :
    List.Forall₂ orderSym (tagWord i (if i then y else x)) (edgeWord x y) := by
  induction x generalizing y with
  | nil =>
    obtain rfl : y = [] := by simpa using le.symm
    cases i <;> exact .nil
  | cons a x ih =>
    cases y with
    | nil => simp at le
    | cons b y =>
      have r := ih y (by simpa using le)
      cases i
      · exact .cons (Or.inr ⟨a,b,rfl,Or.inl rfl⟩) r
      · exact .cons (Or.inr ⟨a,b,rfl,Or.inr rfl⟩) r

def Legal (W : List G → Prop) (R : List G → List G → Prop) (z : List (Sym G)) :=
  (∃ i x, W x ∧ z = tagWord i x) ∨
  ∃ x y, W x ∧ W y ∧ (x = y ∨ R x y) ∧ z = edgeWord x y

def Tagged (S : List G → Prop) (z : List (Sym G)) := ∃ i x, S x ∧ z = tagWord i x

theorem edges_identify {W S T : List G → Prop} {R : List G → List G → Prop}
    (len : ∀ x y, R x y → x.length = y.length) (P : List (Sym G) → Prop)
    (agree : ∀ x y, Legal W R x → Legal W R y → List.Forall₂ orderSym x y → (P x ↔ P y))
    (s : ∀ z, Tagged S z → P z) (t : ∀ z, Tagged T z → ¬ P z) :
    Invariant W S T R (fun x => P (tagWord false x)) := by
  have link : ∀ x y, W x → W y → (x = y ∨ R x y) →
      (P (tagWord false x) ↔ P (tagWord true y)) := by
    intro x y l r e
    have eq := e.elim (fun d => congrArg List.length d) (len x y)
    have a : Legal W R (edgeWord x y) := Or.inr ⟨x,y,l,r,e,rfl⟩
    exact (agree _ _ (Or.inl ⟨_,_,l,rfl⟩) a (edge_order x y eq false)).trans
      (agree _ _ (Or.inl ⟨_,_,r,rfl⟩) a (edge_order x y eq true)).symm
  exact ⟨fun x p => s _ ⟨_,_,p,rfl⟩,fun x p => t _ ⟨_,_,p,rfl⟩,
    fun x y l r e => (link x y l r (Or.inr e)).trans (link y y r r (Or.inl rfl)).symm⟩

variable [Fintype G]

def wordTree (J : Band) (L : List (Sym G) → Prop) (t : Board J) :=
  ∃ (z : List (Sym G)) (games : ℕ → Sym G → Board J), L z ∧
    (∀ i (p : i < z.length) a, W (games i a) ↔ orderSym a (z[i])) ∧
    t = ((List.range z.length).foldr (fun i x =>
      joinAt (pad J) x (hub (pad J) (games i) Finset.univ.toList)) (fun _ => (false,base J)))

noncomputable def blockSide (l h : Board J) (z : Sym G) :=
  hub (pad J) (fun a => if orderSym a z then h else l) Finset.univ.toList

noncomputable def word (l h : Board J) (z : List (Sym G)) :=
  z.foldr (fun a t => joinAt (pad J) t (blockSide l h a)) (fun _ => (false,base J))

theorem words_ok {l h : Board J} (lose : ¬ W l) (win : W h) {L : List (Sym G) → Prop}
    {z : List (Sym G)} (hz : L z) : wordTree J L (word l h z) := by
  let games := fun (i : ℕ) (a : Sym G) => if ∃ b, z[i]? = some b ∧ orderSym a b then h else l
  refine ⟨z,games,hz,?_,?_⟩
  · intro i p a
    simp only [games,List.getElem?_eq_getElem p,Option.some.injEq,exists_eq_left']
    split <;> simp_all
  · have step : ∀ (i : ℕ) (p : i < z.length), hub (pad J) (games i) Finset.univ.toList =
        blockSide l h (z[i]) := by
      intro i p
      simp only [games,List.getElem?_eq_getElem p,Option.some.injEq,exists_eq_left',blockSide]
    have aux : ∀ n, n ≤ z.length →
        (List.range n).map (fun i => hub (pad J) (games i) Finset.univ.toList) =
        (z.take n).map (blockSide l h) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro p
        rw [List.range_succ,List.map_append,ih (by omega),List.take_add_one,List.getElem?_eq_getElem (by omega : n < z.length)]
        simp only [List.map_append,Option.toList_some,List.map_cons,List.map_nil,step n p]
    have eq := aux z.length le_rfl
    rw [List.take_length] at eq
    have e := congrArg (fun v : List (Board J) =>
      v.foldr (fun a t => joinAt (pad J) t a) (fun _ => (false,base J))) eq.symm
    simpa only [List.foldr_map,word] using e

theorem word_mono {l h : Board J} (B : Machine J Q) (pair : VectorLE B l h)
    {x y : List (Sym G)} (m : List.Forall₂ orderSym x y) :
    VectorLE B (word l h x) (word l h y) := by
  induction m with
  | nil => exact fun _ => id
  | @cons x y xs ys e _ ih =>
    have inc : ∀ a, orderSym a x → orderSym a y := by
      intro a p
      rcases p with rfl|⟨i,j,rfl,zz⟩
      · exact e
      · rcases e with rfl|⟨_,_,_,z|z⟩
        · exact Or.inr ⟨_,_,rfl,zz⟩
        · contradiction
        · contradiction
    have r : VectorLE B (blockSide l h x) (blockSide l h y) := by
      apply hub_mono
      intro a q
      by_cases u : orderSym a x
      · simp [u,inc a u]
      · simp only [ite_eq_right u]
        split
        · exact pair q
        · exact id
    intro q
    change Accept B q (joinAt _ (word l h xs) (blockSide l h x)) →
      Accept B q (joinAt _ (word l h ys) (blockSide l h y))
    rw [join_exact,join_exact]
    apply B.mono
    intro z
    split
    · exact r _
    · exact ih _



noncomputable def forwardReader (B : Machine J Q) (q : Q) (l h : Board J) :
    Reader G ((Q → Prop) → Prop) where
  start v := v q
  next P a v := P (fun r => B.delta r (pad J) (fun z =>
    if z.1 then Accept B z.2.1 (blockSide l h (.inl (false,a))) else v z.2.1))
  final P := P (fun r => Accept B r (fun _ => (false,base J)))

theorem forward_exact (B : Machine J Q) (q : Q) (l h : Board J) (x : List G) :
    Reads (forwardReader B q l h) x ↔ Accept B q (word l h (tagWord false x)) := by
  let R := forwardReader (G := G) B q l h
  suffices ∀ P, R.final (x.foldl R.next P) ↔
      P (fun r => Accept B r (word l h (tagWord false x))) from this R.start
  induction x with
  | nil => exact fun _ => Iff.rfl
  | cons a x ih =>
    intro P
    rw [List.foldl_cons,ih]
    apply iff_of_eq
    apply congrArg P
    funext r
    exact propext (join_exact B r (pad J) (word l h (tagWord false x))
      (blockSide l h (.inl (false,a)))).symm

theorem extract_invariant {W S T : List G → Prop} {R : List G → List G → Prop}
    (len : ∀ x y, R x y → x.length = y.length) (legalT : ∀ x, T x → W x)
    (part : Partition J (wordTree J (Legal W R)) (wordTree J (Tagged S)) (wordTree J (Tagged T))) :
    ∃ (Y : Type) (_ : Fintype Y) (B : Reader G Y), Invariant W S T R (Reads B) := by
  classical
  obtain ⟨C,h,s,t,d⟩ := part
  unfold Recognizes at h
  choose Y fin B q e using h
  obtain ⟨l,u,lose,win,pair⟩ := simultaneous B
  let P := fun z : List (Sym G) => C true (word l u z)
  have agree : ∀ x y, Legal W R x → Legal W R y → List.Forall₂ orderSym x y → (P x ↔ P y) := by
    intro x y a b m
    have inc : ∀ i, C i (word l u x) → C i (word l u y) :=
      fun i p => (e i _).mp (word_mono (B i) (pair i) m (q i) ((e i _).mpr p))
    exact ⟨inc true,fun p => (d _ (words_ok lose win a)).mpr
      (fun r => (d _ (words_ok lose win b)).mp p (inc false r))⟩
  have labels : ∀ z, Tagged T z → ¬ P z := by
    intro z lz
    have v := t _ (words_ok lose win lz)
    have sub : Legal W R z := by
      obtain ⟨i,x,p,rfl⟩ := lz
      exact Or.inl ⟨i,x,legalT _ p,rfl⟩
    exact fun w => (d _ (words_ok lose win sub)).mp w v
  have inv := edges_identify len P agree (S := S) (fun _ a => s _ (words_ok lose win a)) labels
  let F := forwardReader (G := G) (B true) (q true) l u
  have eq : Reads F = fun x => P (tagWord false x) := by
    funext x
    exact propext ((forward_exact _ _ _ _ _).trans (e true _))
  exact ⟨_,inferInstance,F,eq.symm ▸ inv⟩

end Index
