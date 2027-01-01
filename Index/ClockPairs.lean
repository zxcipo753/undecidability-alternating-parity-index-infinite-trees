module
public import Index.ClockTracks
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open Mark
variable {D : Type}
variable {Y : Type} {K : Band}

def separateAdvice (B : Test K Y Q) (q : Q) (letter : D → Y) (row : D → Advice K Q)
    (i : Bool) : Condition A D := fun e x s =>
  ∃ l, (∀ z, s z (.inr (i,l z))) ∧ common e x (letter ∘ l) B q (row ∘ l)

theorem separate_query [Fintype A] [Fintype D] [Fintype Q] (Z : Type)
    (o : List (Bit A D)) (B : Test K Y Q) (q : Q) (letter : D → Y)
    (row : D → Advice K Q) (i : Bool) {c : Pair J true}
    (adj : color J c.high = color J c.low+1) :
    detects J Z o (separateAdvice B q letter row i) := by
  let j := fun y : D => (Sum.inr (i,y) : Bit A D)
  let P := fun s : Bit A D → Prop => ∃ y, s (j y) ∧ (row y q).1
  obtain ⟨a,r,v⟩ := side_formula Z o (letter_test J P) () (fun _ => true)
    (fun _ _ _ h _ ⟨y,w,k⟩ => ⟨y,h _ w,k⟩)
  obtain ⟨p,n,u⟩ := track_query Z o j (traceTest B letter row c) (fun _ => false)
    none (fun _ h => h.2 i)
  refine ⟨.conj a p,⟨⟨r.1,n.1⟩,r.2,n.2⟩,fun X M x h e => ?_⟩
  change (interp M a Empty.elim x ∧ interp M p Empty.elim x) ↔ _
  rw [v,u X M x h e,one_step (mixed_bound _ _ _ _)]
  constructor
  · rintro ⟨⟨y,k,w⟩,l,m,t⟩
    have d := e.2 i _ y _ k (m _)
    subst y
    exact ⟨l,m,(serial_trace_exact (letter := letter) (row := row) (t := l)
      (reaches_side _ _) adj).mpr ⟨w,t⟩⟩
  · rintro ⟨l,m,t⟩
    obtain ⟨w,k⟩ := (serial_trace_exact (letter := letter) (row := row) (t := l)
      (B := B) (q := q) (reaches_side _ _) adj).mp t
    exact ⟨⟨_,m _,w⟩,l,m,k⟩

theorem guarded_table (B : SideTests X A D) {V Y : Bool → (X → A) → Prop}
    (cover : Covers B.base (fun i l => B.base l ∧ V i l) Y) (sound : ∀ i w, B.correct i w → V i (B.letter i ∘ w))
    (s : SignalsAt X A D) (m : Mark) (e : graphDecode B s = .letter m) :
    Table m (graphFlags B Y s) := by
  by_cases n : exclusiveBits s
  swap
  · simp [graphDecode,n] at e
  by_cases d : readBase B s
  · obtain ⟨x,a,u⟩ := d
    have h : readBase B s := ⟨x,a,u⟩
    have b := fun i => unique_base n a (Y i)
    by_cases l : readPair B s
    · have certain : ∀ i, ¬ differentAt B s i → Y i x ∧ ¬ Y (!i) x :=
        fun i r => cover.2 i x ⟨u,projected B sound a l r⟩
      by_cases p : differentAt B s true
      · by_cases q : differentAt B s false
        · simp [graphDecode,n,h,l,p,q] at e
        · have t := certain false q
          simp [graphDecode,n,h,l,p,q] at e
          subst m
          simp [Table,graphFlags,h,l,p,q,b,t.1]; exact t.2
      · have q : differentAt B s false := by
          by_contra bad
          exact (certain false bad).2 (certain true p).1
        have t := certain true p
        simp [graphDecode,n,h,l,p] at e
        subst m
        simp [Table,graphFlags,h,l,p,q,b,t.1]; exact t.2
    · simp [graphDecode,n,h,l] at e
      subst m
      obtain ⟨i,y⟩ := (cover.1 _).mp u
      exact ⟨iff_of_false l (by simp),fun _ => iff_of_false (fun t => l t.2.1) (by simp),
        i,h,(b i).mpr y⟩
  · by_cases l : readPair B s
    · simp [graphDecode,n,d,l] at e
      subst m
      simp [Table,graphFlags,d,l]
    · simp [graphDecode,n,d,l] at e



open SyntaxCode Effective
variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Letter J) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated J) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Board J → Prop}

variable [∀ i, Fintype (S i)] (al : Listing (Z × Bool))
  (o : List (Bit (Letter J) (Ledger J L S)))

theorem row_query (width : 3 ≤ K.width) (i : Bool) :
    ∃ t : ℕ → Probe K Z, Numbered al t ∧ (∀ n, Green (t n)) ∧
      ∀ n (X : Type) (M : LampFrame Z X) (x : X), FullEdges M.edge →
        exclusiveBits (lit o M x) →
        (interp M (t n) Empty.elim x ↔
          ∃ w, (∀ y, lit o M x y (.inr (i,w y))) ∧ (tracks U r B q n M.edge x).correct i w) := by
  obtain ⟨c,d⟩ := adjacent_pair width true
  let p := fun w : Ledger J L S => w.1.2
  obtain ⟨a,k,g⟩ := separate_query Z o (B i) (q i) Prod.fst
    (fun w : Ledger J L S => w.2 i) i d
  let s := fun n b => inspectCheck (J := K) (Z := Z) o p i (clockTest n) b
  refine ⟨fun n => .conj a (insist (s n)),num_and (Computable.const _)
    (num_insist (clock_number K al o p i)),fun n => green_and k
      (insist_ready (fun b => inspect_ready o p i _ b)),?_⟩
  intro n X M x m e
  have same (t : SidePoint M.edge x → Ledger J L S) (h : ∀ y, lit o M x y (.inr (i,t y))) :
      interp M (insist (s n)) Empty.elim x ↔
      checked (reachableSide M.edge x) (p ∘ t) (clockTest n) :=
    (insist_exact _ _ _).trans (forall_congr' (fun y => inspect_exact o p i M x e t h _ y))
  change (interp M a Empty.elim x ∧ interp M (insist (s n)) Empty.elim x) ↔ _
  rw [g X M x m e]
  exact ⟨fun ⟨⟨t,h,w⟩,v⟩ => ⟨t,h,w,(same t h).mp v⟩,
    fun ⟨t,h,w,v⟩ => ⟨⟨t,h,w⟩,(same t h).mpr v⟩⟩

theorem rows_query (width : 3 ≤ K.width) :
    ∃ t : ℕ → Probe K Z, Numbered al t ∧ (∀ n, Green (t n)) ∧
      ∀ n (X : Type) (M : LampFrame Z X) (x : X), FullEdges M.edge →
        exclusiveBits (lit o M x) →
        (interp M (t n) Empty.elim x ↔
          readPair (tracks U r B q n M.edge x) (lit o M x)) := by
  obtain ⟨a,u,k,g⟩ := row_query U r B q al o width false
  obtain ⟨b,v,j,h⟩ := row_query U r B q al o width true
  refine ⟨fun n => .conj (a n) (b n),num_and u v,fun n => green_and (k n) (j n),?_⟩
  intro n X M x m e
  exact (and_congr (g n X M x m e) (h n X M x m e)).trans
    ⟨fun w i => by cases i; exact w.1; exact w.2,fun w => ⟨w false,w true⟩⟩

end SerialProof
end Index
