module
public import Index.Total
@[expose] public section
namespace Index
open scoped Classical
variable {A I Q : Type} {J : Band} {S : I → Type}

abbrev Signals (A I : Type) := A × (I → Prop)
def MonotoneInput (B : Test J (Signals A I) Q) :=
  ∀ q a (p r : I → Prop) P, (∀ i, p i → r i) → B.delta q (a,p) P → B.delta q (a,r) P

def sample (K : I → Tree A → Prop) (t : Tree A) : Tree (Signals A I) :=
  fun u => (t (slot u),fun i => K i (subtree t (true::slot u)))

abbrev Expanded (Q : Type) (S : I → Type) := Q ⊕ ((Bool × Q) ⊕ Sigma S)

def expand (B : Test J (Signals A I) Q) (C : ∀ i, Test J A (S i)) (z : ∀ i, S i) :
    Test J A (Expanded Q S) where
  delta s a P := match s with
    | .inl q => ∃ r : I → Prop,
        (∀ i, r i → P (true,.inr (.inr ⟨i,z i⟩),base J)) ∧
        B.delta q (a,r) (fun w => P (false,.inr (.inl (w.1,w.2.1)),w.2.2))
    | .inr (.inl (d,q)) => P (d,.inl q,base J)
    | .inr (.inr x) =>
      (C x.1).delta x.2 a (fun w => P (w.1,.inr (.inr ⟨x.1,w.2.1⟩),w.2.2))
  mono s a P T h := by
    rcases s with q | (⟨d,q⟩|x)
    · exact fun ⟨r,l,e⟩ => ⟨r,fun i u => h _ (l i u),B.mono _ _ _ _ (fun _ => h _) e⟩
    · exact h _
    · exact (C x.1).mono _ _ _ _ (fun _ => h _)

def enter (S : I → Type) (x : Pos Q) : Pos (Expanded Q S) := (slot x.1,.inl x.2)
def queryState (Q : Type) (z : ∀ i, S i) (i : I) : Expanded Q S := .inr (.inr ⟨i,z i⟩)

variable {B : Test J (Signals A I) Q} {C : ∀ i, Test J A (S i)} {z : ∀ i, S i}
  {t : Tree A} {K : I → Tree A → Prop}

theorem query_exact (ok : ∀ i t, Accept (C i) (z i) t ↔ K i t) (u : Addr) (i : I) :
    Win (run (expand B C z) t) true (true::slot u,queryState Q z i) ↔ (sample K t u).2 i := by
  rw [subtree_exact]
  let f : Pos (S i) → Pos (Expanded Q S) := fun x => (x.1,.inr (.inr ⟨i,x.2⟩))
  have inj : Function.Injective f := by rintro ⟨u,r⟩ ⟨v,s⟩; simp [f]
  exact (embed (H := run (expand B C z) (subtree t (true::slot u)))
    (run_bound (C i) (subtree t (true::slot u))) f inj (fun _ _ => Iff.rfl) ([],z i)).trans (ok i _)

theorem via_mid {E : Pos (Expanded Q S) → Val (Pos (Expanded Q S))}
    {x : Pos (Expanded Q S)} {u : Addr} {w : Atom J Q}
    (h : E x (color J w.2.2) (false::slot u,.inr (.inl (w.1,w.2.1))))
    (m : E (false::slot u,.inr (.inl (w.1,w.2.1))) (color J (base J)) (enter S (w.1::u,w.2.1))) :
    Route E x (color J w.2.2) (enter S (w.1::u,w.2.1)) := by
  have e := two_edges h m
  rwa [max_eq_left (show color J (base J) ≤ color J w.2.2 from Nat.le_add_right _ _)] at e

theorem expand_move {b : Bool} (mono : MonotoneInput B)
    (ok : ∀ i t, Accept (C i) (z i) t ↔ K i t) (R : Region (run (expand B C z) t) b)
    (x : Pos Q) (p : R.dom (enter S x)) :
    Move (run B (sample K t)) b x (fun k y => Route R.edge (enter S x) k (enter S y)) := by
  obtain ⟨u,q⟩ := x
  have root := R.play _ p
  cases b
  · intro bad
    apply root
    refine ⟨(sample K t u).2,?_,?_⟩
    · intro i l e
      exact excludes ((query_exact (B := B) ok u i).mpr l) ⟨R,R.stay _ _ _ e⟩
    · apply B.mono _ _ _ _ _ bad
      intro w n e
      apply n
      apply via_mid (w := w) e
      by_contra h
      exact R.play _ (R.stay _ _ _ e) h
  · obtain ⟨r,s,e⟩ := root
    apply mono q (t (slot u)) r (sample K t u).2 _ _
    · apply B.mono _ _ _ _ _ e
      intro w l
      exact via_mid (w := w) l (R.play _ (R.stay _ _ _ l))
    · intro i v
      exact (query_exact (B := B) ok u i).mp ⟨R,R.stay _ _ _ (s i v)⟩

theorem expand_excludes {b : Bool} (mono : MonotoneInput B)
    (ok : ∀ i t, Accept (C i) (z i) t ↔ K i t) {q : Q}
    (p : Win (run (expand B C z) t) b ([],.inl q))
    (w : Win (run B (sample K t)) (!b) ([],q)) : False := by
  obtain ⟨R,h⟩ := p
  obtain ⟨T,l⟩ := w
  let X := {x : Pos Q // R.dom (enter S x) ∧ T.dom x}
  let E := fun (x : X) c (y : X) =>
    Route R.edge (enter S x) c (enter S y) ∧ T.edge x c y
  have step : ∀ x, ∃ k y, E x k y := by
    intro x
    obtain ⟨k,y,r,s⟩ := meet_move (expand_move mono ok R x x.property.1) (T.play _ x.property.2)
    have d : R.dom (enter S y) := by
      obtain ⟨n,z',c,j,_,last,edges,_⟩ := r
      cases n with
      | zero => omega
      | succ n => rw [← last]; exact R.stay _ _ _ (edges n (by omega)).1
    exact ⟨k,⟨y,d,T.stay _ _ _ s⟩,r,s⟩
  obtain ⟨p,c,_,path⟩ := chain E ⟨([],q),h,l⟩ step
  have eq := good_unique (route_parity R.parity (fun i => enter S (p i)) c (fun i => (path i).1))
    (T.parity (fun i => (p i).val) c (fun i => (path i).2))
  cases b <;> contradiction

theorem compile_queries [Fintype Q] [Fintype I] (mono : MonotoneInput B) (q : Q)
    (ok : ∀ i, Recognizes J (K i)) :
    Recognizes J (fun t => Accept B q (sample K t)) := by
  classical
  unfold Recognizes at ok
  choose S fin C z h using ok
  refine ⟨Expanded Q S,inferInstance,expand B C z,.inl q,fun t => ⟨?_,?_⟩⟩
  · intro p
    exact (determined (run_bound B (sample K t)) ([],q)).resolve_right
      (expand_excludes (b := true) mono h p)
  · intro e
    exact (determined (run_bound (expand B C z) t) ([],.inl q)).resolve_right
      (fun p => expand_excludes (b := false) mono h p e)

end Index
