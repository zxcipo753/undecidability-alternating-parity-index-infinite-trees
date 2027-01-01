module
public import Index.Layers
@[expose] public section
namespace Index

open scoped Classical
variable {J : Band} {Q A : Type} {l h : Color J}

def RoundColors (l h : Color J) := EvenP (color J h) = true ∧
  (l = h ∨ (color J l < color J h ∧ EvenP (color J l) = false))

theorem round_good (a : RoundColors l h) {c : ℕ → ℕ}
    (two : ∀ i, c i = color J l ∨ c i = color J h) :
    Good true c ↔ Often (fun i => c i = color J h) := by
  rcases a with ⟨e,rfl|⟨lt,s⟩⟩
  · have all : ∀ i, c i = color J l := fun i => (two i).elim id id
    exact ⟨fun _ i => ⟨i,le_rfl,all i⟩,fun r => ⟨_,⟨⟨0,fun i _ => (all i).le⟩,r⟩,e⟩⟩
  · refine ⟨fun w => ?_,fun r => ⟨_,⟨⟨0,fun i _ =>
      (two i).elim (fun k => k.le.trans lt.le) Eq.le⟩,r⟩,e⟩⟩
    by_contra bad
    obtain ⟨n,b⟩ := no_often bad
    have eq : ∀ i ≥ n, c i = color J l := fun i t => (two i).resolve_right (b i t)
    exact Bool.false_ne_true (good_unique (u := c) (b := true)
      ⟨_,⟨⟨n,fun i t => (eq i t).le⟩,fun i =>
        ⟨max n i,le_max_right _ _,eq _ (le_max_left _ _)⟩⟩,s⟩ w)

abbrev Debt (Q : Type) := (Q → Prop) × (Q → Prop)
def freshDebt (q : Q) : Debt Q := ((· = q),fun _ => False)
def clearDebt (s : Debt Q) := ∀ q, ¬ s.2 q
def owed (s : Debt Q) (q : Q) := clearDebt s ∨ s.2 q

def bpExit (l h : Color J) (s : Debt Q) (f : Bool → Debt Q) (q : Q) (z : Atom J Q) :=
  (z.2.2 = l ∨ z.2.2 = h) ∧ (f z.1).1 z.2.1 ∧
    (owed s q → z.2.2 ≠ h → (f z.1).2 z.2.1)

def breakpoint (B : Test J A Q) (l h : Color J) : NPTA J A (Debt Q) :=
  fun s a k f => k = (if clearDebt s then h else l) ∧
    ∀ q, s.1 q → B.delta q a (bpExit l h s f q)

variable {B : Test J A Q} {t : Tree A} {q : Q}

def advanceDebt (B : Test J A Q) (t : Tree A) (R : Region (run B t) true) (l h : Color J)
    (u : Addr) (s : Debt Q) (d : Bool) : Debt Q :=
  (fun r => R.dom (d::u,r),fun r => l ≠ h ∧ ∃ x, s.1 x ∧ owed s x ∧
    R.edge (u,x) (color J l) (d::u,r))

theorem breakpoint_forward [Fintype Q] (a : RoundColors l h) (supp : Supports B [l,h])
    (w : Accept B q t) : NRun (breakpoint B l h) (freshDebt q) t := by
  obtain ⟨R,r⟩ := w
  let s := sprout (freshDebt q) (advanceDebt B t R l h)
  let c := fun u => if clearDebt (s u) then h else l
  have dom : ∀ u x, (s u).1 x → R.dom (u,x) := by
    rintro (_|⟨d,u⟩) x
    · exact fun e => (show x = q from e).symm ▸ r
    · exact id
  refine ⟨s,c,rfl,fun u => ⟨rfl,fun x e => ?_⟩,fun p down => ?_⟩
  · apply supp _ _ _ _ _ (R.play _ (dom u x e))
    rintro ⟨d,y,k⟩ m v
    have two : k = l ∨ k = h := by simpa using m
    refine ⟨two,R.stay _ _ _ v,fun debt ne => ?_⟩
    obtain rfl := two.resolve_right ne
    exact ⟨ne,x,e,debt,v⟩
  · apply (round_good a (fun i => by unfold c; split <;> simp)).mpr
    by_contra no
    obtain ⟨n,b⟩ := no_often no
    let u := fun i => p (n+i)
    have ne : ∀ i, ¬ clearDebt (s (u i)) := by
      intro i e
      exact b (n+i) (by omega) (by simp only [c,show p (n+i) = u i from rfl,ite_eq_left e])
    have levels : ∀ i, ∃ x, (s (u i)).2 x := fun i =>
      Classical.byContradiction (fun bad => ne i (fun x y => bad ⟨x,y⟩))
    have prev : ∀ i y, (s (u (i+1))).2 y →
        ∃ x, (s (u i)).2 x ∧ R.edge (u i,x) (color J l) (u (i+1),y) := by
      intro i y
      obtain ⟨d,eq⟩ := down (n+i)
      rw [show u (i+1) = d :: u i from eq]
      rintro ⟨_,x,_,o,v⟩
      exact ⟨x,o.resolve_left (ne i),v⟩
    obtain ⟨f,_,e⟩ := finite_layers (fun i => (s (u i)).2)
      (fun i x y => R.edge (u i,x) (color J l) (u (i+1),y)) levels prev
    have g := R.parity (fun i => (u i,f i)) (fun _ => color J l) e
    obtain ⟨i,_,eq⟩ := (round_good a (fun _ => Or.inl rfl)).mp g 0
    have k : color J l = color J h := eq
    apply b n le_rfl
    unfold c
    split
    · rfl
    · exact k

theorem breakpoint_backward (a : RoundColors l h)
    (w : NRun (breakpoint B l h) (freshDebt q) t) : Accept B q t := by
  obtain ⟨s,c,start,rule,ok⟩ := w
  let E := fun (x : Pos Q) (k : ℕ) (y : Pos Q) =>
    ∃ z, bpExit l h (s x.1) (fun d => s (d::x.1)) x.2 z ∧
      k = color J z.2.2 ∧ y = (z.1::x.1,z.2.1)
  refine ⟨⟨fun x => (s x.1).1 x.2,E,?_,?_,?_⟩,by dsimp only; rw [start]; rfl⟩
  · intro x m
    exact B.mono _ _ _ _ (fun z e => ⟨z,e,rfl,rfl⟩) ((rule x.1).2 x.2 m)
  · rintro _ _ _ ⟨_,p,_,rfl⟩
    exact p.2.1
  · intro v k path
    choose z hit eq child using path
    let p := fun i => (v i).1
    have down : Down p := fun i => ⟨_,congrArg Prod.fst (child i)⟩
    have two : ∀ i, k i = color J l ∨ k i = color J h := by
      intro i
      rw [eq i]
      exact Or.imp (congrArg (color J)) (congrArg (color J)) (hit i).1
    apply (round_good a two).mpr
    by_contra no
    obtain ⟨n,b⟩ := no_often no
    have ne : color J l ≠ color J h := fun e => b n le_rfl
      ((two n).elim (fun d => d.trans e) id)
    have small : ∀ i, color J (c (p i)) = color J l ∨ color J (c (p i)) = color J h := by
      intro i; rw [(rule _).1]; split <;> simp
    have resets : Often (fun i => clearDebt (s (p i))) := by
      intro j
      obtain ⟨i,m,r⟩ := (round_good a small).mp (ok p down) j
      refine ⟨i,m,?_⟩
      by_contra d
      rw [(rule _).1,ite_eq_right d] at r
      exact ne r
    obtain ⟨m,mn,g⟩ := resets n
    have debt : ∀ i ≥ m, owed (s (p i)) (v i).2 := by
      intro i u
      induction i,u using Nat.le_induction with
      | base => exact Or.inl g
      | succ i mi ih =>
        right
        unfold p
        rw [child i]
        exact (hit i).2.2 ih (fun r => b i (by omega) ((eq i).trans (congrArg _ r)))
    obtain ⟨j,mj,g'⟩ := resets (m+1)
    have step : ∀ i ≥ m, (s (p (i+1))).2 (v (i+1)).2 := by
      intro i mi
      unfold p
      rw [child i]
      exact (hit i).2.2 (debt i mi) (fun r => b i (by omega) ((eq i).trans (congrArg _ r)))
    have y := step (j-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at y
    exact g' _ y

theorem breakpoint_exact [Fintype Q] (a : RoundColors l h) (supp : Supports B [l,h])
    (q : Q) (t : Tree A) : NRun (breakpoint B l h) (freshDebt q) t ↔ Accept B q t :=
  ⟨breakpoint_backward a,breakpoint_forward a supp⟩

end Index
