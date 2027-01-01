module
public import Index.BuchiBands
public import Index.FrameAlphabet
@[expose] public section
namespace Index
namespace LinearFrame
open scoped Classical
open PrefixTopology SerialProof
set_option maxHeartbeats 1200000
variable {J : Band} {A Q X V : Type}

def spineAt : ℕ → Addr
  | 0 => []
  | n+1 => false :: spineAt n

theorem spine_length (n : ℕ) : (spineAt n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spineAt,ih]

def comb (w : ℕ → A) (a : A) : Tree A :=
  fun u => if true ∈ u then a else w u.length

theorem read_spine (w : ℕ → A) (a : A) (n : ℕ) : comb w a (spineAt n) = w n := by
  have h : true ∉ spineAt n := by induction n <;> simp_all [spineAt]
  simp only [comb,spine_length,h,ite_false]

theorem off_spine (w : ℕ → A) (a : A) (n : ℕ) :
    subtree (comb w a) (true :: spineAt n) = fun _ => a := by
  funext u
  simp [subtree,comb]

abbrev WordTable (J : Band) (A Q : Type) := Q → A → Color J → Q → Prop

def reads (D : WordTable J A Q) (q : Q) (w : ℕ → A) :=
  ∃ (s : ℕ → Q) (k : ℕ → Color J), s 0 = q ∧
    (∀ i, D (s i) (w i) (k i) (s (i+1))) ∧ Good true (fun i => color J (k i))

def linearize (D : NPTA J A Q) (a : A) : WordTable J A Q :=
  fun q x k r => ∃ f, D q x k f ∧ f false = r ∧ Accept (nondetTest D) (f true) (fun _ => a)

theorem project_run (D : NPTA J A Q) (a : A) (q : Q) (w : ℕ → A) :
    reads (linearize D a) q w ↔ NRun D q (comb w a) := by
  let t := comb w a
  let B := nondetTest D
  constructor
  · rintro ⟨s,k,z,v,g⟩
    unfold linearize at v
    choose f h e u using v
    apply (nondet_run _ _ _).mp
    apply (determined (run_bound B t) ([],q)).resolve_right
    rintro ⟨P,b⟩
    have step (i : ℕ) (m : P.dom (spineAt i,s i)) :
        P.edge (spineAt i,s i) (color J (k i)) (spineAt (i+1),s (i+1)) := by
      by_contra no
      apply P.play _ m
      refine ⟨k i,f i,by rw [show t (spineAt i) = _ from read_spine w a i]; exact h i,?_⟩
      rintro (_|_)
      · rw [e i]
        exact no
      · intro x
        have hit : Win (run B t) true (true::spineAt i,f i true) := by
          rw [subtree_exact,show subtree t (true::spineAt i) = _ from off_spine w a i]
          exact u i
        exact excludes hit ⟨P,P.stay _ _ _ x⟩
    have dom (i : ℕ) : P.dom (spineAt i,s i) := by
      induction i with
      | zero => rw [z]; exact b
      | succ i ih => exact P.stay _ _ _ (step i ih)
    exact (Ne.symm Bool.false_ne_true) (good_unique g
      (P.parity (fun i => (spineAt i,s i)) _ (fun i => step i (dom i))))
  · intro x
    obtain ⟨s,k,z,r,g⟩ := x
    have win (u : Addr) : Win (run B t) true (u,s u) := by
      rw [subtree_exact,nondet_run]
      refine ⟨fun v => s (v ++ u),fun v => k (v ++ u),rfl,fun v => r (v ++ u),fun p l => ?_⟩
      apply g (fun i => p i ++ u)
      intro i
      obtain ⟨d,e⟩ := l i
      exact ⟨d,by simp only [e,List.cons_append]⟩
    refine ⟨s ∘ spineAt,k ∘ spineAt,z,fun i => ?_,g spineAt (fun _ => ⟨false,rfl⟩)⟩
    have y := win (true::spineAt i)
    rw [subtree_exact,show subtree t (true::spineAt i) = _ from off_spine w a i] at y
    exact ⟨fun d => s (d::spineAt i),by rw [← read_spine w a i]; exact r _,rfl,y⟩

end LinearFrame
end Index
