module
public import Index.Scan
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A D X Q : Type} [Fintype A] [Fintype D]

noncomputable def markers (A D : Type) [Fintype A] [Fintype D] (J : Band)
    (i : Bit A D) (t : Board J) := W (probe i Finset.univ.toList t)

theorem marker_tests (J : Band) (i : Bit A D) : Recognizes J (markers A D J i) :=
  probe_test _ _ _

theorem collision_test (J : Band) :
    Recognizes J (fun t : Board J => Clash (unpack A D t)) := by
  let P : Signals (Letter J) (Bit A D) → Prop := fun x =>
    (∃ a b, x.2 (.inl a) ∧ x.2 (.inl b) ∧ a ≠ b) ∨
      ∃ i a b, x.2 (.inr (i,a)) ∧ x.2 (.inr (i,b)) ∧ a ≠ b
  apply iff_language (some_queries (marker_tests J) P _)
  · intro t
    constructor
    · rintro ⟨u,h|⟨i,e⟩⟩
      · exact Or.inl ⟨u,h⟩
      · exact Or.inr ⟨i,u,e⟩
    · rintro (⟨u,e⟩|⟨i,u,e⟩)
      · exact ⟨u,Or.inl e⟩
      · exact ⟨u,Or.inr ⟨i,e⟩⟩
  · rintro _ _ _ m (⟨a,b,l,r,n⟩|⟨i,a,b,l,r,n⟩)
    · exact Or.inl ⟨a,b,m _ l,m _ r,n⟩
    · exact Or.inr ⟨i,a,b,m _ l,m _ r,n⟩

def Protected (J : Band) (P : Side A D → Prop) :=
  Recognizes J (fun t : Board J => Clash (unpack A D t) ∨ P (unpack A D t))

variable {P N : Side A D → Prop}

theorem protected_and (h : Protected J P) (k : Protected J N) :
    Protected J (fun s => P s ∧ N s) :=
  iff_language (inter h k) (fun _ => by tauto)

theorem protected_or (h : Protected J P) (k : Protected J N) :
    Protected J (fun s => P s ∨ N s) :=
  iff_language (union_test h k) (fun _ => by tauto)

def readTrack (idx : X → Bit A D) (B : Test J X Q) : Test J (Signals (Letter J) (Bit A D)) Q where
  delta q x P := ∃ a, x.2 (idx a) ∧ B.delta q a P
  mono _ _ _ _ m := fun ⟨a,l,e⟩ => ⟨a,l,B.mono _ _ _ _ m e⟩

theorem track_test (idx : X → Bit A D) (select : Side A D → Bits X)
    (view : ∀ (t : Board J) u a, select (unpack A D t) u a ↔ bitAt t u (idx a))
    (clean : ∀ s, ¬ Clash s → ¬ Collision (select s))
    {K : Tree X → Prop} (test : Recognizes J K) :
    Protected J (fun s => ∃ x, Full (select s) x ∧ K x) := by
  obtain ⟨Q,fin,B,q,h⟩ := test
  have pos : MonotoneInput (readTrack idx B) :=
    fun _ _ _ _ _ m ⟨a,l,e⟩ => ⟨a,m _ l,e⟩
  have cover := all_queries (marker_tests (A := A) (D := D) J)
    (fun z => ∃ a, z.2 (idx a)) (fun _ _ _ m ⟨a,l⟩ => ⟨a,m _ l⟩)
  apply iff_language (union_test (collision_test (A := A) (D := D) J) (inter cover (compile_queries pos q (marker_tests J))))
  intro t
  by_cases c : Clash (unpack A D t)
  · exact iff_of_true (Or.inl c) (Or.inl c)
  have eq : ∀ x, Full (select (unpack A D t)) x →
      (Accept (readTrack idx B) q (sample (markers A D J) t) ↔ K x) := by
    intro x e
    rw [← h]
    apply embed (run_bound B x) id Function.injective_id _ ([],q)
    intro z T
    constructor
    · exact fun p => ⟨x z.1,(view t _ _).mp (e z.1),p⟩
    · rintro ⟨a,l,p⟩
      have y := (unique_track (clean _ c) e z.1 a).mp ((view t _ _).mpr l)
      subst a
      exact p
  simp only [c,false_or]
  constructor
  · rintro ⟨l,p⟩
    choose x y using l
    have e : Full (select (unpack A D t)) x := fun u => (view t u _).mpr (y u)
    exact ⟨x,e,(eq x e).mp p⟩
  · rintro ⟨x,e,p⟩
    exact ⟨fun u => ⟨_,(view t u _).mp (e u)⟩,(eq x e).mpr p⟩

theorem base_test {U : Tree A → Prop} (test : Recognizes J U) :
    Protected J (D := D) (BaseOK U) :=
  track_test Sum.inl Side.baseBits (fun _ _ _ => Iff.rfl) (fun _ n e => n (Or.inl e)) test

variable {V : Bool → Tree A → Prop} {C : Certificates A D V}

theorem cert_test (ok : ∀ i, Recognizes J (C.correct i)) : Protected J (CertOK C) := by
  have test := fun i => track_test (fun d => Sum.inr (i,d) : D → Bit A D) (fun s => s.certBits i)
    (J := J) (fun _ _ _ => Iff.rfl) (fun _ n e => n (Or.inr ⟨i,e⟩)) (ok i)
  exact iff_language (protected_and (test false) (test true)) (fun t => by simp [CertOK])

theorem mismatch_test (J : Band) (C : Certificates A D V) (i : Bool) :
    Protected J (fun s => Mismatch C s i) := by
  let P : Signals (Letter J) (Bit A D) → Prop := fun s =>
    ∃ a b, s.2 (.inl a) ∧ s.2 (.inr (i,b)) ∧ a ≠ C.letter i b
  exact union_test (collision_test (A := A) (D := D) J) (some_queries (marker_tests J) P
    (fun _ _ _ m ⟨a,b,h,l,e⟩ => ⟨a,b,m _ h,m _ l,e⟩))

variable {U : Tree A → Prop}

theorem exception_tests (test : Recognizes J U) (ok : ∀ i, Recognizes J (C.correct i)) :
    Recognizes J (fun t : Board J => decoder U C t ≠ .bottom) ∧
    Recognizes J (fun t : Board J => decoder U C t = .top) := by
  have d := base_test (D := D) test
  have c := cert_test ok
  exact ⟨iff_language (protected_or d c) (fun t => (exceptions U C (unpack A D t)).1.symm),
    iff_language (protected_and d (protected_and c (protected_and
      (mismatch_test J C false) (mismatch_test J C true))))
      (fun t => (exceptions U C (unpack A D t)).2.symm)⟩

inductive Request where
  | cert
  | hard (i : Bool)
  | predict (i : Bool)
  deriving DecidableEq

instance : Fintype Request where
  elems := {.cert,.hard false,.hard true,.predict false,.predict true}
  complete := by rintro (_|(_|_)|(_|_)) <;> decide

def flags (P : Request → Prop) : Flags :=
  ⟨P .cert,fun i => P (.hard i),fun i => P (.predict i)⟩

def ask (r : Flags) : Request → Prop
  | .cert => r.C
  | .hard i => r.H i
  | .predict i => r.R i

theorem side_tests (test : Recognizes J U) (ok : ∀ i, Recognizes J (C.correct i))
    (dis : ∀ x, V false x → ¬ V true x) (cover : Feasible J U V) :
    ∃ L : Request → Board J → Prop, (∀ i, Recognizes J (L i)) ∧
      ∀ t m, decoder U C t = .letter m → Table m (flags (fun i => L i t)) := by
  obtain ⟨Y,h,p⟩ := cover
  let L := fun i (t : Board J) => Clash (unpack A D t) ∨ ask (sideFlags U C Y (unpack A D t)) i
  refine ⟨L,?_,?_⟩
  · rintro (_|i|i)
    · exact cert_test ok
    · exact protected_and (base_test test) (protected_and (cert_test ok) (mismatch_test J C (!i)))
    · exact protected_and (base_test test) (base_test (h i))
  · intro t m e
    have n : ¬ Clash (unpack A D t) := by intro l; simp [decoder,decode,l] at e
    simp only [L,n,false_or]
    exact decode_table p dis C _ _ e

end Index
