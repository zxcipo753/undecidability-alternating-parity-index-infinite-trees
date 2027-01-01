module
public import Index.Solve
public import Index.PositiveGap
@[expose] public section
namespace Index

variable {J : Band} {Q A X : Type}

-- One choice of rule supplies both successors. A transition carries
-- a priority, which can equally be stored on the next state.
abbrev NPTA (J : Band) (A Q : Type) := Q → A → Color J → (Bool → Q) → Prop

def nondetTest (D : NPTA J A Q) : Test J A Q where
  delta q a P := ∃ c f, D q a c f ∧ ∀ d, P (d,f d,c)
  mono _ _ _ _ m := fun ⟨c,f,h,l⟩ => ⟨c,f,h,fun d => m _ (l d)⟩

def sprout (x : X) (f : Addr → X → Bool → X) : Tree X
  | [] => x
  | d::u => f u (sprout x f u) d

def Down (p : ℕ → Addr) := ∀ i, ∃ d, p (i+1) = d :: p i

def NRun (D : NPTA J A Q) (q : Q) (t : Tree A) :=
  ∃ (s : Tree Q) (c : Tree (Color J)), s [] = q ∧
    (∀ u, D (s u) (t u) (c u) (fun d => s (d::u))) ∧
    ∀ p, Down p → Good true (fun i => color J (c (p i)))

theorem nondet_run (D : NPTA J A Q) (q : Q) (t : Tree A) :
    Accept (nondetTest D) q t ↔ NRun D q t := by
  classical
  constructor
  · rintro ⟨R,r⟩
    have rule : ∀ (u : Addr) (a : Q), ∃ c f, R.dom (u,a) →
        D a (t u) c f ∧ ∀ d, R.edge (u,a) (color J c) (d::u,f d) := by
      intro u a
      by_cases h : R.dom (u,a)
      · obtain ⟨c,f,v,w⟩ := R.play _ h
        exact ⟨c,f,fun _ => ⟨v,w⟩⟩
      · exact ⟨base J,fun _ => a,fun l => (h l).elim⟩
    choose k f ok using rule
    let s := sprout q f
    have dom : ∀ u, R.dom (u,s u) := by
      intro u
      induction u with
      | nil => exact r
      | cons d u ih => exact R.stay _ _ _ ((ok u _ ih).2 d)
    refine ⟨s,fun u => k u (s u),rfl,fun u => (ok u _ (dom u)).1,fun p l => ?_⟩
    apply R.parity (fun i => (p i,s (p i)))
    intro i
    obtain ⟨d,e⟩ := l i
    rw [e]
    exact (ok _ _ (dom _)).2 d
  · rintro ⟨s,c,z,r,h⟩
    let E := fun (u : Pos Q) (k : ℕ) (v : Pos Q) =>
      k = color J (c u.1) ∧ v.2 = s v.1 ∧ ∃ d, v.1 = d::u.1
    refine ⟨⟨fun x => x.2 = s x.1,E,?_,fun _ _ _ e => e.2.1,?_⟩,z.symm⟩
    · rintro ⟨u,a⟩ (e : a = s u)
      subst a
      exact ⟨c u,fun d => s (d::u),r u,fun d => ⟨rfl,rfl,d,rfl⟩⟩
    · intro p v e
      rw [funext (fun i => (e i).1)]
      exact h (fun i => (p i).1) (fun i => (e i).2.2)

def generatorGame (D : NPTA J A Q) : Arena Q where
  step q P := ∃ a c f, D q a c f ∧ ∀ d, P (color J c) (f d)
  mono _ _ _ h := fun ⟨a,c,f,r,w⟩ => ⟨a,c,f,r,fun d => h _ _ (w d)⟩

theorem generator_bound (D : NPTA J A Q) :
    Bounded (generatorGame D) (J.lo+J.width) := by
  rintro _ _ _ h ⟨a,c,f,r,w⟩
  exact ⟨a,c,f,r,fun d => h _ (Nat.add_lt_add_left c.isLt _) _ (w d)⟩

def Generated (Q : Type) (t : Tree A) :=
  ∃ (q : Q) (f : Q → Bool → Q) (a : Q → A), t = a ∘ sprout q (fun _ => f)

theorem generate_tree (D : NPTA J A Q) (q : Q) (w : Win (generatorGame D) true q) :
    ∃ t, Generated Q t ∧ NRun D q t := by
  classical
  obtain ⟨R,h⟩ := w
  obtain ⟨a₀,_⟩ := R.play _ h
  have rule : ∀ x, ∃ a c f, R.dom x → D x a c f ∧ ∀ d, R.edge x (color J c) (f d) := by
    intro x
    by_cases hx : R.dom x
    · obtain ⟨a,c,f,v,j⟩ := R.play _ hx
      exact ⟨a,c,f,fun _ => ⟨v,j⟩⟩
    · exact ⟨a₀,base J,fun _ => q,fun l => (hx l).elim⟩
  choose a c f spec using rule
  let s := sprout q (fun _ => f)
  have dom : ∀ u, R.dom (s u) := by
    intro u
    induction u with
    | nil => exact h
    | cons d u ih => exact R.stay _ _ _ ((spec _ ih).2 d)
  refine ⟨a ∘ s,⟨q,f,a,rfl⟩,s,c ∘ s,rfl,fun u => (spec _ (dom u)).1,fun p l => ?_⟩
  apply R.parity (s ∘ p)
  intro i
  obtain ⟨d,e⟩ := l i
  simp only [Function.comp_apply,e]
  exact (spec _ (dom _)).2 d

theorem nondet_nonempty (D : NPTA J A Q) (q : Q) :
    Win (generatorGame D) true q ↔ ∃ t, NRun D q t := by
  constructor
  · intro w
    obtain ⟨t,_,e⟩ := generate_tree D q w
    exact ⟨t,e⟩
  · rintro ⟨t,s,c,start,rule,h⟩
    apply (determined (generator_bound D) q).resolve_right
    rintro ⟨R,r⟩
    let Y := {u : Addr // R.dom (s u)}
    let E := fun (u : Y) (k : ℕ) (v : Y) => k = color J (c u) ∧
      R.edge (s u) k (s v) ∧ ∃ d, v.val = d :: u.val
    have step : ∀ u, ∃ k v, E u k v := by
      intro u
      have pick : ∃ d, R.edge (s u) (color J (c u)) (s (d::u.val)) := by
        by_contra no
        exact R.play _ u.property ⟨t u,c u,_,rule u,fun d e => no ⟨d,e⟩⟩
      obtain ⟨d,e⟩ := pick
      exact ⟨_,⟨d::u.val,R.stay _ _ _ e⟩,rfl,e,d,rfl⟩
    obtain ⟨p,v,_,e⟩ := chain E ⟨[],by rw [start]; exact r⟩ step
    have bad := R.parity (fun i => s (p i)) v (fun i => (e i).2.1)
    rw [funext (fun i => (e i).1)] at bad
    exact Bool.false_ne_true (good_unique bad (h (fun i => p i) (fun i => (e i).2.2)))

def ndGenerate (al : Listing A) (st : Listing Q) (J : Band)
    (read : Q → A → Color J → (Bool → Q) → Bool) : StepBits Q :=
  fun q v => al.states.any fun a => (List.finRange J.width).any fun k =>
    st.states.any fun l => st.states.any fun r =>
      read q a k (fun i => if i then r else l) && v (color J k) l && v (color J k) r

theorem nd_generate {D : NPTA J A Q} (al : Listing A) (st : Listing Q)
    (read : Q → A → Color J → (Bool → Q) → Bool)
    (exactly : ∀ q a k f, read q a k f = true ↔ D q a k f) :
    ReadsStep (generatorGame D) (ndGenerate al st J read) := by
  intro q v
  simp only [ndGenerate,List.any_eq_true,Bool.and_eq_true,exactly]
  constructor
  · rintro ⟨a,_,c,_,l,_,r,_,⟨h,u⟩,w⟩
    refine ⟨a,c,_,h,?_⟩
    rintro (_|_)
    · exact u
    · exact w
  · rintro ⟨a,c,f,h,u⟩
    have e : (fun i : Bool => if i then f true else f false) = f := by
      funext i; cases i <;> rfl
    exact ⟨a,al.all _,c,List.mem_finRange _,f false,st.all _,f true,st.all _,
      ⟨by rwa [e],u false⟩,u true⟩

def ndNonempty (al : Listing A) (st : Listing Q) (J : Band)
    (read : Q → A → Color J → (Bool → Q) → Bool) (q : Q) :=
  @solveArena Q st.eq st (J.lo+J.width) (ndGenerate al st J read) q

theorem nd_nonempty_exact {D : NPTA J A Q} (al : Listing A) (st : Listing Q)
    (read : Q → A → Color J → (Bool → Q) → Bool)
    (exactly : ∀ q a k f, read q a k f = true ↔ D q a k f) (q : Q) :
    ndNonempty al st J read q = true ↔ ∃ t, NRun D q t :=
  (@solve_arena Q _ _ st.eq st (generator_bound D) _ (nd_generate al st read exactly) q).trans
    (nondet_nonempty D q)

end Index
