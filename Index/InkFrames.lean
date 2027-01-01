module
public import Index.InkUnbounded
public import Index.GuardedReduction
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

open Branching

def admits (K : Band) (positiveOnly fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ q : Mu K Unit Bool Empty, q.ranked Empty.elim ∧
    (positiveOnly = true → q.positive (· ≤ ·)) ∧ FrameEquivalent true fin q p

def least (k : ℕ) (positiveOnly fin : Bool) (p : Mu J Unit Bool Empty) :=
  (∃ K, K.width = k ∧ admits K positiveOnly fin p) ∧
    ∀ K, K.width < k → ¬ admits K positiveOnly fin p

theorem marked_ordinary (fin : Bool) {p : Modal J Bool Empty} (n : numbered Empty.elim p)
    {H : Tree Bool → Prop} (a : ∀ t, meaning t p Empty.elim [] ↔ H t) :
    admits K false fin (Branching.marked p) ↔ Recognizes K H := by
  constructor
  · rintro ⟨q,m,_,e⟩
    obtain ⟨Q,f,D,z,v⟩ := frame_pull directionTags false q m
    refine ⟨Q,f,pull D (fun b => ((),b)),z,fun t =>
      (v (fun u => ((),t u))).trans ((canonical_agree listBool fin m (marked_rank n) e
        (encodeFrame directionTags (bitSystem t) false) (encoded_degree _ _ _)
        (original directionTags [])).trans ?_)⟩
    exact (guarded_trace directionTags (bitSystem t) false (bitForm p) []).trans
      ((Iff.of_eq (congrFun (bit_form_exact t p Empty.elim) [])).trans (a t))
  · intro h
    obtain ⟨q,m,e⟩ := to_modal h
    exact ⟨Branching.marked q,marked_rank m,by simp,marked_agree (fun t => (e t).trans (a t).symm) fin⟩

theorem marked_ordered (fin : Bool) {p : Modal J Bool Empty} (n : numbered Empty.elim p)
    {H : Tree Bool → Prop} (a : ∀ t, meaning t p Empty.elim [] ↔ H t) :
    admits K true fin (Branching.marked p) ↔ PositiveLetter K H := by
  simpa only [admits,true_implies] using (marked_index (K := K) fin n a)

theorem ordered_minimum (fin : Bool) {p : Modal J Bool Empty} (n : numbered Empty.elim p)
    {H : Tree Bool → Prop} (a : ∀ t, meaning t p Empty.elim [] ↔ H t)
    (k : PositiveLetter K H) (m : PositiveMinimum H K.width) :
    least K.width true fin (Branching.marked p) :=
  ⟨⟨K,rfl,(marked_ordered fin n a).mpr k⟩,fun I l v =>
    m.2 I.width l (positive_count ((marked_ordered fin n a).mp v))⟩

theorem guarded_gap (width : 3 ≤ J.width) (lt : J.width < G.width)
    (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i, ∃ h : IncreasingCode J (f i).1,
      let a := Branching.marked (readModal (f i).1 h.1)
      OrderedCode G (f i).2 ∧ meaningOf listBool (f i).1 = meaningOf listBool (f i).2 ∧
      a.ranked Empty.elim ∧ ∀ fin, FrameIncreasing true fin a ∧
        least J.width false fin a ∧ admits G true fin a ∧
        (p i ↔ admits J true fin a) ∧ (p i ↔ least J.width true fin a) ∧
        (¬ p i ↔ least G.width true fin a) := by
  obtain ⟨f,c,w⟩ := prescribed_gap width lt p hp
  refine ⟨f,c,fun i => ?_⟩
  obtain ⟨u,o,e,m,y,s,l⟩ := w i
  obtain ⟨k,a⟩ := read_modal _ u.1
  have high : PositiveLetter G (meaningOf listBool (f i).1) := by
    obtain ⟨d,r,b,g⟩ := o
    rw [e,← b]
    exact ⟨_,inferInstance,matrixTest (same listBool) d.bits,d.start,g,
      fun t => by simp [meaningOf,r]; rfl⟩
  have low : Recognizes J (meaningOf listBool (f i).1) :=
    (match_exists _ _).mp ⟨_,(match_spec _ _ _).mpr ⟨u.1,rfl⟩⟩
  refine ⟨u,o,e,marked_rank k,fun fin => ⟨marked_monotone fin _ a u.2,
    ⟨⟨J,rfl,(marked_ordinary fin k a).mpr low⟩,fun I h v =>
      m.2 _ h (count_bound ((marked_ordinary fin k a).mp v))⟩,
    (marked_ordered fin k a).mpr high,y.trans (marked_ordered fin k a).symm,
    ⟨fun z => ordered_minimum fin k a (y.mp z) (s.mp z),?_⟩,
    ⟨fun z => ordered_minimum fin k a high (l.mp z),
      fun z t => z.2 J lt ((marked_ordered fin k a).mpr (y.mp t))⟩⟩⟩
  rintro ⟨⟨I,e',v⟩,_⟩
  by_contra bad
  exact (l.mp bad).2 I.width (e'.symm ▸ lt) (positive_count ((marked_ordered fin k a).mp v))

end Cost
end Index
