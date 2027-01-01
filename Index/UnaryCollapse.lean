module
public import Index.UnaryModels
public import Index.DependencyBlocks
@[expose] public section
namespace Index
namespace LinearFrame
open scoped Classical
open PrefixTopology SerialProof
set_option maxHeartbeats 1200000
variable {J : Band} {A Q X V : Type}

variable {R : A → A → Prop}

theorem one_compile [Fintype A] {P : Tree (Symbol A) → Prop} (z : Presentation P) (a : Symbol A)
    (rf : ∀ x, R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (m : ∀ v w, (∀ i, grows R (v i) (w i)) → P (comb v a) → P (comb w a)) :
    ∃ q : Mu buchiBand Unit A Empty, q.ranked Empty.elim ∧ q.positive R ∧
      ∀ (X : Type) (M : Frame Unit A X) f, Step M f → ∀ x,
        interp M q Empty.elim x ↔ P (comb (sequence M f x) a) := by
  let _ := z.states.eq
  let Y := watchMonitor z.band z.states
  let _ := enumerated (bundleList Y z.states)
  let D := bundleRules Y z.test
  let s := bundleStart Y z.start
  let T := linearize D a
  let B := nondetTest (lowerTable T (grows R))
  have refl : ∀ x, grows R x x := fun _ => ⟨rf _,rfl⟩
  have trans : ∀ x y z, grows R x y → grows R y z → grows R x z :=
    fun _ _ _ r t => ⟨tr _ _ _ r.1 t.1,r.2.trans t.2⟩
  obtain ⟨p,r,o,e⟩ := mixed_formula B (s,none) (fun _ => false) refl trans (lower_order T trans)
  have l (w : ℕ → Symbol A) : reads T s w ↔ P (comb w a) :=
    (project_run D a s w).trans ((remove_alternation Y _ _ _).trans (z.spec _))
  refine ⟨stutter p,stutter_rank p _ r,stutter_order p o,fun X M f h x => ?_⟩
  let w := sequence M f x
  let F : Frame Bool (Symbol A) Addr := ⟨levels w,treeEdges⟩
  rw [stutter_exact h]
  refine (bisim_closed (flagged_bisim M f x) p (x := []) (y := x) rfl).symm.trans
    ((e Addr F []).trans ?_)
  refine (functional_mixed (Equiv.refl _) (fun _ _ _ => Iff.rfl) (levels w) B (s,none) _).trans ?_
  change Accept B (s,none) (levels w) ↔ P (comb w a)
  rw [nondet_run,lower_table]
  exact ⟨fun ⟨v,u,y⟩ => m v w u ((l v).mp y),fun b => ⟨w,fun _ => refl _,(l _).mpr b⟩⟩

def Same (p : Mu J Unit A Empty) {K : Band} (q : Mu K Unit A Empty) :=
  ∀ (X : Type) (M : Frame Unit A X), UpToOne M → ∀ x, interp M q Empty.elim x ↔ interp M p Empty.elim x

def FitsBand (p : Mu J Unit A Empty) (R : A → A → Prop) (K : Band) :=
  ∃ q : Mu K Unit A Empty, q.ranked Empty.elim ∧ q.positive R ∧ Same p q

theorem inverse_order (p : Mu (up J) Unit A V)
    (m : p.positive (fun x y => R y x)) : (invert (J := J) p).positive R := by
  induction p with
  | atom h =>
    intro x y v
    change (!h x) = true → (!h y) = true
    simp only [Bool.not_eq_true']
    intro e
    cases u : h y
    · rfl
    · exact False.elim (Bool.false_ne_true (e.symm.trans (m _ _ v u)))
  | var => trivial
  | dia _ _ i | box _ _ i | bind _ _ i => exact i m
  | conj _ _ i j | disj _ _ i j => exact ⟨i m.1,j m.2⟩

theorem both_ranked [Fintype A] (a : Symbol A) {p : Mu J Unit A Empty}
    (n : p.ranked Empty.elim) (rf : ∀ x, R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (h : MonoAt false p R) : FitsBand p R buchiBand ∧ FitsBand p R coBand := by
  let z := slotPresentation listUnit p n
  have v (X : Type) (M : Frame Unit A X) (f : X → X) (m : Step M f) (x : X) :=
    bisim_closed (via_word m x a) p (x := []) (y := x) ⟨0,rfl,rfl⟩
  obtain ⟨q,y,w,u⟩ := one_compile z a rf tr (fun _ _ => compare_words h a (rf _))
  let S := fun x y => R y x
  have l (v w : ℕ → Symbol A) (g : ∀ i, grows S (v i) (w i)) :
      ¬ interp (slotTree listUnit (comb v a)) p Empty.elim [] →
      ¬ interp (slotTree listUnit (comb w a)) p Empty.elim [] :=
    mt (compare_words h a (rf _) (fun i => ⟨(g i).1,(g i).2.symm⟩))
  obtain ⟨r,j,k,e⟩ := one_compile (negatePresentation z) a (R := S) rf
    (fun _ _ _ t s => tr _ _ _ s t) l
  refine ⟨⟨q,y,w,?_⟩,⟨invert (J := coBand) r,invert_rank _ _ j,inverse_order _ k,?_⟩⟩
  · intro X M b x
    obtain ⟨f,m⟩ := step_exists (one_slot.mp b)
    exact (u X M f m x).trans (v X M f m x)
  · intro X M b x
    obtain ⟨f,m⟩ := step_exists (one_slot.mp b)
    exact (invert_closed (J := coBand) M r x).trans ((not_congr (e X M f m x)).trans
      (not_not.trans (v X M f m x)))

end LinearFrame
end Index
