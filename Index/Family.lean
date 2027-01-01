module
public import Index.Diagonal
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

@[expose] public section
namespace Index
variable {J : Band} {A I : Type} {Q : I → Type}

structure Positive (X : Type) where
  fn : (X → Prop) → Prop
  mono : ∀ P S : X → Prop, (∀ i, P i → S i) → fn P → fn S

abbrev SumQ (Q : I → Type) := Option (Sigma Q)

def familyStep (B : ∀ i, Test J A (Q i)) (a : A) (P : Atom J (SumQ Q) → Prop)
    (z : Sigma Q) := (B z.1).delta z.2 a (fun x => P (x.1,some ⟨z.1,x.2.1⟩,x.2.2))

def combine (B : ∀ i, Test J A (Q i)) (F : Positive (Sigma Q)) : Test J A (SumQ Q) where
  delta q a P := match q with
    | none => F.fn (familyStep B a P)
    | some z => familyStep B a P z
  mono q a P S h := by
    have up : ∀ z, familyStep B a P z → familyStep B a S z :=
      fun z => (B z.1).mono _ _ _ _ (fun _ => h _)
    cases q with
    | none => exact F.mono _ _ up
    | some z => exact up z

theorem local_exact (B : ∀ i, Test J A (Q i)) (F : Positive (Sigma Q))
    (t : Tree A) (i : I) (u : Addr) (q : Q i) :
    Win (run (combine B F) t) true (u,some ⟨i,q⟩) ↔ Win (run (B i) t) true (u,q) := by
  let f := fun z : Pos (Q i) => (z.1, (some ⟨i,z.2⟩ : SumQ Q))
  have inj : Function.Injective f := by
    rintro ⟨v,r⟩ ⟨w,s⟩
    simp [f]
  exact embed (run_bound (B i) t) f inj (fun _ _ => Iff.rfl) (u,q)

theorem combine_exact (B : ∀ i, Test J A (Q i)) (F : Positive (Sigma Q))
    (t : Tree A) : Accept (combine B F) none t ↔ F.fn (fun z => Accept (B z.1) z.2 t) := by
  unfold Accept
  rw [one_step (run_bound _ _)]
  change F.fn (familyStep B (t []) (exits J [] (fun _ => Win (run (combine B F) t) true))) ↔ _
  apply iff_of_eq
  apply congrArg F.fn
  funext z
  apply propext
  rw [← local_exact B F t z.1 [] z.2,one_step (run_bound _ _)]
  rfl

theorem positive_closure [Fintype I] {L : I → Tree A → Prop} (h : ∀ i, Recognizes J (L i))
    (F : Positive I) : Recognizes J (fun t => F.fn (fun i => L i t)) := by
  classical
  unfold Recognizes at h
  choose Q fin B q he using h
  let H : Positive (Sigma Q) := ⟨fun P => F.fn (fun i => P ⟨i,q i⟩),
    fun _ _ l => F.mono _ _ (fun _ => l _)⟩
  refine ⟨SumQ Q,inferInstance,combine B H,none,fun t => ?_⟩
  rw [combine_exact]
  change F.fn (fun i => Accept (B i) (q i) t) ↔ _
  simp only [he]

-- Lemma 2.2, including all states of all tests at once.
theorem simultaneous [Fintype I] [∀ i, Fintype (Q i)] (B : ∀ i, Machine J (Q i)) :
    ∃ l h : Board J, ¬ W l ∧ W h ∧ ∀ i q, Accept (B i) q l → Accept (B i) q h := by
  classical
  by_contra no
  let F : Positive (Sigma Q) := {
    fn := fun P => ∃ l : Board J, ¬ W l ∧ ∀ i q, Accept (B i) q l → P ⟨i,q⟩
    mono := fun _ _ m ⟨l,r,e⟩ => ⟨l,r,fun i q a => m _ (e i q a)⟩ }
  apply no_complement J
  refine ⟨SumQ Q,inferInstance,combine B F,none,fun g => ?_⟩
  rw [combine_exact]
  exact ⟨fun ⟨l,r,h⟩ w => no ⟨l,g,r,w,h⟩,fun t => ⟨g,t,fun _ _ => id⟩⟩

end Index
