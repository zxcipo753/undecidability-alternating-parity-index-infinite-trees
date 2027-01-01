module
public import Index.Coding
@[expose] public section
namespace Index
open scoped Classical
variable {A Q : Type} {J K : Band}

def Supports (B : Test J A Q) (l : List (Color J)) :=
  ∀ q a (P S : Atom J Q → Prop), (∀ x, x.2.2 ∈ l → P x → S x) → B.delta q a P → B.delta q a S

def AtMost (L : Tree A → Prop) (n : ℕ) :=
  ∃ (J : Band) (Q : Type) (_ : Fintype Q) (B : Test J A Q) (q : Q) (l : List (Color J)),
    l.Pairwise (· < ·) ∧ l.length ≤ n ∧ Supports B l ∧ ∀ t, Accept B q t ↔ L t

def Renames (l : List (Color J)) (f : Color J → Color K) :=
  (∀ i ∈ l, EvenP (color K (f i)) = EvenP (color J i)) ∧
  ∀ i ∈ l, ∀ j ∈ l, color J i ≤ color J j → color K (f i) ≤ color K (f j)

theorem image_good {b : Bool} {l : List (Color J)} {f : Color J → Color K} (m : Renames l f)
    (p : ℕ → Color J) (h : ∀ i, p i ∈ l)
    (g : Good b (fun i => color J (p i))) : Good b (fun i => color K (f (p i))) := by
  obtain ⟨k,⟨⟨n,t⟩,hit⟩,par⟩ := g
  obtain ⟨j,_,r⟩ := hit 0
  refine ⟨color K (f (p j)),⟨⟨n,fun i a => m.2 _ (h i) _ (h j) ((t i a).trans r.ge)⟩,?_⟩,?_⟩
  · intro i
    obtain ⟨v,e,z⟩ := hit i
    exact ⟨v,e,le_antisymm (m.2 _ (h v) _ (h j) (z.le.trans r.ge))
      (m.2 _ (h j) _ (h v) (r.le.trans z.ge))⟩
  · exact (m.1 _ (h j)).trans ((congrArg EvenP r).trans par)

theorem rename_win {b : Bool} {B : Test J A Q} {l : List (Color J)} {f : Color J → Color K}
    (s : Supports B l) (m : Renames l f) {t : Tree A} {q : Q}
    (w : Win (run B t) b ([],q)) : Win (run (widen B f) t) b ([],q) := by
  obtain ⟨R,p⟩ := w
  let E := fun x c y => ∃ i ∈ l, c = color K (f i) ∧ R.edge x (color J i) y
  refine ⟨⟨R.dom,E,?_,?_,?_⟩,p⟩
  · intro x d
    have e := R.play _ d
    cases b
    · intro a
      apply e
      apply s _ _ _ _ _ a
      exact fun z lz r h => r ⟨_,lz,rfl,h⟩
    · exact s _ _ _ _ (fun z lz r => ⟨_,lz,rfl,r⟩) e
  · rintro _ _ _ ⟨_,_,_,r⟩
    exact R.stay _ _ _ r
  · intro u c path
    choose k r h e using path
    rw [funext h]
    exact image_good m k r (R.parity u _ e)

theorem rename_index {B : Test J A Q} {l : List (Color J)} {f : Color J → Color K}
    (s : Supports B l) (m : Renames l f) (t : Tree A) (q : Q) :
    Accept (widen B f) q t ↔ Accept B q t :=
  ⟨fun p => (determined (run_bound B t) ([],q)).resolve_right
    (fun w => excludes p (rename_win s m w)),rename_win s m⟩

def Fits (J : Band) (s : ℕ) : List (Color J) → Prop
  | [] => True
  | i::_ => EvenP s = EvenP (color J i)

theorem start_parity (J : Band) (l : List (Color J)) (s : ℕ) :
    Fits J s l ∨ Fits J (s+1) l := by
  cases l with
  | nil => exact Or.inl trivial
  | cons i l =>
    simp only [Fits,parity_succ]
    cases EvenP s <;> cases EvenP (color J i) <;> decide

theorem number_colors (l : List (Color J)) (ord : l.Pairwise (· < ·))
    (s : ℕ) (fits : Fits J s l) :
    ∃ f : Color J → ℕ, (∀ i ∈ l, s ≤ f i ∧ f i < s+l.length ∧
      EvenP (f i) = EvenP (color J i)) ∧
      ∀ i ∈ l, ∀ j ∈ l, color J i ≤ color J j → f i ≤ f j := by
  induction l generalizing s with
  | nil => exact ⟨fun _ => s,by simp⟩
  | cons a l ih =>
    obtain ⟨lt,h⟩ := List.pairwise_cons.mp ord
    obtain ⟨r,le,bd,g⟩ : ∃ r, s ≤ r ∧ r ≤ s+1 ∧ Fits J r l := by
      rcases start_parity J l s with t|t
      · exact ⟨s,le_rfl,by omega,t⟩
      · exact ⟨s+1,by omega,le_rfl,t⟩
    obtain ⟨f,m,n⟩ := ih h r g
    let F := fun i => if i = a then s else f i
    have tail : ∀ i ∈ l, F i = f i := fun i u => ite_eq_right (lt i u).ne'
    have hd : F a = s := by simp [F]
    refine ⟨F,?_,?_⟩
    · intro i u
      rw [List.length_cons]
      rcases List.mem_cons.mp u with rfl|w
      · rw [hd]; exact ⟨le_rfl,by omega,fits⟩
      · rw [tail _ w]
        exact ⟨le.trans (m i w).1,by have := (m i w).2.1; omega,(m i w).2.2⟩
    · intro i u j v t
      rcases List.mem_cons.mp u with rfl|u' <;> rcases List.mem_cons.mp v with rfl|v'
      · exact le_rfl
      · rw [hd,tail _ v']; exact le.trans (m j v').1
      · exact False.elim (Nat.not_le_of_lt (Nat.add_lt_add_left (show j.val < i.val from lt i u') J.lo) t)
      · rw [tail _ u',tail _ v']; exact n i u' j v' t

theorem fit_rename (l : List (Color J)) (ord : l.Pairwise (· < ·)) (s : ℕ)
    (fits : Fits J s l) (lo : K.lo ≤ s) (room : s+l.length ≤ K.lo+K.width) :
    ∃ f : Color J → Color K, Renames l f := by
  obtain ⟨f,m,n⟩ := number_colors l ord s fits
  let g := fun i => if p : i ∈ l then (⟨f i-K.lo,by
    have := m i p
    omega⟩ : Color K) else base K
  have eq : ∀ i ∈ l, color K (g i) = f i := by
    intro i p
    simp only [g,dite_eq_left p,color]
    exact Nat.add_sub_of_le (lo.trans (m i p).1)
  refine ⟨g,fun i u => ?_,fun i u j v h => ?_⟩
  · rw [eq _ u]; exact (m _ u).2.2
  · rw [eq _ u,eq _ v]; exact n i u j v h

theorem count_bound {L : Tree A → Prop} (h : Recognizes J L) : AtMost L J.width := by
  obtain ⟨Q,fin,B,q,e⟩ := h
  refine ⟨J,Q,fin,B,q,List.finRange _,?_,by simp,?_,e⟩
  · exact List.pairwise_lt_finRange _
  · exact fun _ _ _ _ l => B.mono _ _ _ _ (fun x => l x (by simp))

theorem fit_language {L : Tree A → Prop} {B : Test J A Q} [Fintype Q] {q : Q}
    {l : List (Color J)} (ord : l.Pairwise (· < ·)) (sub : Supports B l)
    (e : ∀ t, Accept B q t ↔ L t) (s : ℕ)
    (p : Fits J s l) (lo : K.lo ≤ s) (room : s + l.length ≤ K.lo + K.width) :
    Recognizes K L := by
  obtain ⟨f,m⟩ := fit_rename l ord s p lo room
  exact ⟨_,inferInstance,widen B f,q,fun t => (rename_index sub m t q).trans (e t)⟩

theorem fewer {L : Tree A → Prop} {n : ℕ} (h : AtMost L n) (lt : n < J.width) :
    Recognizes J L := by
  obtain ⟨K,Q,fin,B,q,l,ord,le,sub,e⟩ := h
  rcases start_parity K l J.lo with p|p
  · exact fit_language ord sub e _ p le_rfl (by omega)
  · exact fit_language ord sub e _ p (by omega) (by omega)

theorem either_band {L : Tree A → Prop} (h : AtMost L J.width) :
    Recognizes J L ∨ Recognizes (up J) L := by
  obtain ⟨K,Q,fin,B,q,l,ord,le,sub,e⟩ := h
  rcases start_parity K l J.lo with p|p
  · exact Or.inl (fit_language ord sub e _ p le_rfl (by omega))
  · exact Or.inr (fit_language ord sub e _ p le_rfl (Nat.add_le_add_left le _))

end Index
