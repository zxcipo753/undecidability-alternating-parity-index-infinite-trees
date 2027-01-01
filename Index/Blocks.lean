module
public import Index.Sections
@[expose] public section
namespace Index

variable {A M Q : Type} {J : Band}
def slot : Addr → Addr
  | [] => []
  | i::u => i::false::slot u

structure Layout (A M : Type) where
  head : A → M
  mid : A → M
  side : A → Tree M

def build (L : Layout A M) (t : Tree A) : Addr → Addr → M
  | u, [] => L.head (t u)
  | u, true::v => L.side (t u) v.reverse
  | u, [false] => L.mid (t u)
  | u, false::i::v => build L t (i::u) v

def encode (L : Layout A M) (t : Tree A) : Tree M := fun v => build L t [] v.reverse

theorem encode_at (L : Layout A M) (t : Tree A) (u w : Addr) :
    encode L t (w ++ slot u) = build L t u w.reverse := by
  induction u generalizing w with
  | nil => simp [slot,encode]
  | cons i u ih =>
    rw [slot,show w ++ i::false::slot u = (w ++ [i,false]) ++ slot u by simp,ih]
    simp [build]

theorem encode_head (L : Layout A M) (t : Tree A) (u : Addr) :
    encode L t (slot u) = L.head (t u) := encode_at L t u []

theorem encode_mid (L : Layout A M) (t : Tree A) (u : Addr) :
    encode L t (false::slot u) = L.mid (t u) := encode_at L t u [false]

theorem encode_side (L : Layout A M) (t : Tree A) (u : Addr) :
    subtree (encode L t) (true::slot u) = L.side (t u) := by
  funext w
  unfold subtree
  rw [show w ++ true::slot u = (w ++ [true]) ++ slot u by simp,encode_at]
  simp [build]

def collapse (B : Test J M Q) (L : Layout A M) : Test J A Q where
  delta q a P := B.delta q (L.head a) (fun x =>
    if x.1 then Accept B x.2.1 (L.side a) else
      B.delta x.2.1 (L.mid a) (fun y => P (y.1,y.2.1,max x.2.2 y.2.2)))
  mono _ _ _ _ h := by
    apply B.mono
    intro x
    split
    · exact id
    · exact B.mono _ _ _ _ (fun _ => h _)

theorem collapse_mono (B : Test J M Q) (L : Layout A M) (a a' : A)
    (h : L.head a = L.head a') (m : L.mid a = L.mid a')
    (le : ∀ q, Accept B q (L.side a) → Accept B q (L.side a'))
    (q : Q) (P : Atom J Q → Prop) :
    (collapse B L).delta q a P → (collapse B L).delta q a' P := by
  simp only [collapse,h,m]
  apply B.mono
  intro x
  split
  · exact le _
  · exact id

theorem max_color (i j : Color J) :
    color J (max i j) = max (color J i) (color J j) := by
  unfold color
  rcases le_total i j with h|h
  · rw [max_eq_right h,max_eq_right (Nat.add_le_add_left (show i.val ≤ j.val from h) J.lo)]
  · rw [max_eq_left h,max_eq_left (Nat.add_le_add_left (show j.val ≤ i.val from h) J.lo)]

theorem two_edges {X : Type} {E : X → Val X} {x y z : X} {k l : ℕ}
    (e : E x k y) (s : E y l z) : Route E x (max k l) z := by
  let p := fun n : ℕ => if n = 0 then x else if n = 1 then y else z
  let c := fun n : ℕ => if n = 0 then k else l
  refine ⟨2,p,c,by decide,rfl,rfl,?_,?_⟩
  · intro i t
    rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl
    · exact ⟨e,le_max_left _ _⟩
    · exact ⟨s,le_max_right _ _⟩
  · rcases le_total k l with h|h
    · exact ⟨1,by decide,(max_eq_right h).symm⟩
    · exact ⟨0,by decide,(max_eq_left h).symm⟩

def atSlot (z : Pos Q) : Pos Q := (slot z.1,z.2)

variable {B : Test J M Q} {L : Layout A M} {t : Tree A} {b : Bool}

theorem lift_round (R : Region (run B (encode L t)) b) (u : Addr) (q : Q)
    (e : R.dom (slot u,q)) :
    Move (run (collapse B L) t) b (u,q)
      (fun k y => Route R.edge (slot u,q) k (atSlot y)) := by
  have root := R.play _ e
  have side : ∀ r, Win (run B (encode L t)) true (true::slot u,r) ↔
      Accept B r (L.side (t u)) := fun r => by rw [subtree_exact,encode_side]
  cases b
  · intro bad
    apply root
    simp only [run,encode_head]
    apply B.mono _ _ _ _ _ bad
    rintro ⟨d,r,k⟩ h f
    cases d
    · have fail := R.play _ (R.stay _ _ _ f)
      apply fail
      simp only [run,encode_mid]
      apply B.mono _ _ _ _ _ h
      rintro ⟨i,s,l⟩ v w
      apply v
      rw [max_color]
      exact two_edges f w
    · exact excludes ((side r).mpr h) ⟨R,R.stay _ _ _ f⟩
  · simp only [Move,ite_true,run,encode_head] at root
    change (collapse B L).delta q (t u) _
    apply B.mono _ _ _ _ _ root
    rintro ⟨d,r,k⟩ f
    cases d
    · have live := R.play _ (R.stay _ _ _ f)
      simp only [Move,ite_true,run,encode_mid] at live
      apply B.mono _ _ _ _ _ live
      rintro ⟨i,s,l⟩ w
      unfold exits
      rw [max_color]
      exact two_edges f w
    · exact (side r).mp ⟨R,R.stay _ _ _ f⟩

theorem cross_block {q : Q}
    (p : Win (run B (encode L t)) b ([],q))
    (w : Win (run (collapse B L) t) (!b) ([],q)) : False := by
  obtain ⟨R,h⟩ := p
  obtain ⟨S,l⟩ := w
  let X := {z // R.dom (atSlot z) ∧ S.dom z}
  let E := fun (x : X) c (y : X) =>
    Route R.edge (atSlot x) c (atSlot y) ∧ S.edge x c y
  have step : ∀ x, ∃ k y, E x k y := by
    intro x
    obtain ⟨k,y,r,s⟩ := meet_move (lift_round R x.val.1 x.val.2 x.property.1) (S.play _ x.property.2)
    have d : R.dom (atSlot y) := by
      obtain ⟨n,z,c,j,_,last,edges,_⟩ := r
      cases n with
      | zero => omega
      | succ n => rw [← last]; exact R.stay _ _ _ (edges n (by omega)).1
    exact ⟨k,⟨y,d,S.stay _ _ _ s⟩,r,s⟩
  obtain ⟨z,c,_,path⟩ := chain E ⟨([],q),h,l⟩ step
  have eq := good_unique (route_parity R.parity (fun i => atSlot (z i)) c (fun i => (path i).1))
    (S.parity (fun i => (z i).val) c (fun i => (path i).2))
  cases b <;> contradiction

theorem collapse_exact (B : Test J M Q) (L : Layout A M) (t : Tree A) (q : Q) :
    Accept (collapse B L) q t ↔ Accept B q (encode L t) := by
  constructor
  · intro e
    exact (determined (run_bound B (encode L t)) ([],q)).resolve_right
      (fun h => cross_block (b := false) h e)
  · intro h
    exact (determined (run_bound (collapse B L) t) ([],q)).resolve_right (cross_block (b := true) h)

end Index
