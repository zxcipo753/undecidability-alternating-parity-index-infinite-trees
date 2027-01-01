module
public import Index.Recency
@[expose] public section
namespace Index

variable {J : Band} {Q A : Type}

abbrev Row (J : Band) (Q : Type) := Q × Atom J Q → Bool

def FitsRow (B : Test J A Q) (x : Q → Bool) (a : A) (r : Row J Q)
    (f : Bool → Q → Bool) :=
  (∀ q, x q = true → B.delta q a (fun z => r (q,z) = true)) ∧
    ∀ q z, r (q,z) = true → f z.1 z.2.1 = true

def SafeRows (r : Tree (Row J Q)) :=
  ∀ (p : ℕ → Addr) (d : ℕ → Bool) (v : ℕ → Q) (c : ℕ → Color J),
    (∀ i, p (i+1) = d i :: p i) →
    (∀ i, r (p i) (v i,d i,v (i+1),c i) = true) →
    Good true (fun i => color J (c i))

theorem rows_iff [DecidableEq Q] (B : Test J A Q) (q : Q) (t : Tree A) :
    Accept B q t ↔ ∃ (x : Tree (Q → Bool)) (r : Tree (Row J Q)),
      x [] = (fun y => decide (y = q)) ∧
      (∀ u, FitsRow B (x u) (t u) (r u) (fun d => x (d::u))) ∧ SafeRows r := by
  classical
  constructor
  · rintro ⟨R,a⟩
    let x := fun u y => if u = [] then decide (y = q) else decide (R.dom (u,y))
    let f := fun u (z : Q × Atom J Q) =>
      decide (R.edge (u,z.1) (color J z.2.2.2) (z.2.1::u,z.2.2.1))
    have dom : ∀ u y, x u y = true → R.dom (u,y) := by
      intro u y
      cases u
      · simp only [x,ite_true,decide_eq_true_eq]; rintro rfl; exact a
      · simp [x]
    refine ⟨x,f,by simp [x],fun u => ⟨?_,?_⟩,?_⟩
    · intro y e
      exact B.mono _ _ _ _ (fun _ v => decide_eq_true v) (R.play _ (dom _ _ e))
    · intro y z h
      simp only [x,List.cons_ne_nil,ite_false,decide_eq_true_eq]
      exact R.stay _ _ _ (of_decide_eq_true h)
    · intro p d v c down h
      apply R.parity (fun i => (p i,v i))
      intro i
      rw [down i]
      exact of_decide_eq_true (h i)
  · rintro ⟨x,r,z,localStep,safe⟩
    let E := fun (u : Pos Q) (k : ℕ) (v : Pos Q) =>
      ∃ d c, v.1 = d::u.1 ∧ k = color J c ∧ r u.1 (u.2,d,v.2,c) = true
    refine ⟨⟨fun u => x u.1 u.2 = true,E,?_,?_,?_⟩,by simp [z]⟩
    · intro u h
      exact B.mono _ _ _ _ (fun y e => ⟨y.1,y.2.2,rfl,rfl,e⟩) ((localStep u.1).1 u.2 h)
    · rintro u _ v ⟨d,c,l,_,e⟩
      rw [l]
      exact (localStep u.1).2 u.2 (d,v.2,c) e
    · intro p k path
      choose d c h eq e using path
      rw [funext eq]
      exact safe (fun i => (p i).1) d (fun i => (p i).2) c h e

abbrev WatchState (J : Band) (Q : Type) := Q × Color J

-- A bad trace fixes an odd ceiling after an arbitrary cutoff. With
-- several available priorities between the same states, prefer a mark.
def badSlice (r : Row J Q) (d : Bool) : Slice (WatchState J Q) :=
  (fun _ => true,
   fun x y => decide (x.2 = y.2 ∧ EvenP (color J x.2) = false ∧
     ∃ k : Color J, color J k ≤ color J x.2 ∧ r (x.1,d,y.1,k) = true),
   fun x y => r (x.1,d,y.1,x.2))

theorem safe_iff (r : Tree (Row J Q)) :
    SafeRows r ↔ ∀ (p : ℕ → Addr) (d : ℕ → Bool), (∀ i, p (i+1) = d i :: p i) →
      ¬ ThreadHit (fun i => badSlice (r (p i)) (d i)) := by
  constructor
  · rintro safe p d down ⟨f,n,path,marks⟩
    have spec : ∀ i ≥ n, (f i).2 = (f (i+1)).2 ∧ EvenP (color J (f i).2) = false ∧
        ∃ k : Color J, color J k ≤ color J (f i).2 ∧
          r (p i) ((f i).1,d i,(f (i+1)).1,k) = true := by
      intro i l
      exact of_decide_eq_true (path i l).2
    have ceiling : ∀ j, (f (n+j)).2 = (f n).2 := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih => exact (spec (n+j) (by omega)).1.symm.trans ih
    let mark := fun i => r (p i) ((f i).1,d i,(f (i+1)).1,(f i).2)
    have pick : ∀ j, ∃ k : Color J, color J k ≤ color J (f n).2 ∧
        r (p (n+j)) ((f (n+j)).1,d (n+j),(f (n+j+1)).1,k) = true ∧
        (mark (n+j) = true → color J k = color J (f n).2) := by
      intro j
      rw [← ceiling j]
      by_cases z : mark (n+j) = true
      · exact ⟨_,le_rfl,z,fun _ => rfl⟩
      obtain ⟨k,b,v⟩ := (spec (n+j) (by omega)).2.2
      exact ⟨k,b,v,fun e => (z e).elim⟩
    choose k b v hit using pick
    have a := safe (fun j => p (n+j)) (fun j => d (n+j)) (fun j => (f (n+j)).1)
      k (fun j => down (n+j)) v
    have m : Often (fun j => color J (k j) = color J (f n).2) := by
      intro i
      obtain ⟨j,l,e⟩ := marks (n+i)
      refine ⟨j-n,by omega,hit _ ?_⟩
      rw [Nat.add_sub_of_le (by omega : n ≤ j)]
      exact e
    exact Bool.false_ne_true (good_unique (u := fun j => color J (k j))
      ⟨_,⟨⟨0,fun j _ => b j⟩,m⟩,(spec n le_rfl).2.1⟩ a)
  · intro no p d v c down path
    obtain ⟨k,pk⟩ := peak_exists (d := J.lo+J.width) (c := fun i => color J (c i))
      (fun i => Nat.add_le_add_left (c i).isLt.le _)
    cases h : EvenP k
    · obtain ⟨⟨n,b⟩,hit⟩ := pk
      obtain ⟨j,_,e⟩ := hit n
      change color J (c j) = k at e
      apply False.elim
      apply no p d down
      refine ⟨fun i => (v i,c j),n,fun i l => ⟨rfl,?_⟩,?_⟩
      · apply decide_eq_true
        exact ⟨rfl,e.symm ▸ h,c i,(b i l).trans e.ge,path i⟩
      · intro i
        obtain ⟨a,l,t⟩ := hit i
        have eq : c a = c j := Fin.ext (Nat.add_left_cancel (t.trans e.symm))
        exact ⟨a,l,by change r (p a) (v a,d a,v (a+1),c j) = true; rw [← eq]; exact path a⟩
    · exact ⟨k,pk,h⟩

end Index
