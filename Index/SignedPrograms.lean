module
public import Index.FixedCodes
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {J : Band} {D S T : Board J → Prop}

def Sign (D S T : Board J → Prop) (b : Bool) (t : Board J) :=
  ∃ x : Term J D, Signed S T b x ∧ render (tags J) x = t

theorem signs_apart (dis : ∀ t, S t → ¬ T t) (t : Board J) :
    Sign D S T true t → ¬ Sign D S T false t := by
  rintro ⟨x,h,rfl⟩ ⟨y,k,e⟩
  obtain rfl := decoded_term e
  obtain ⟨b,v⟩ := values_exist dis y
  exact Bool.false_ne_true ((k b v).symm.trans (h b v))

theorem signs_partition (width : 3 ≤ J.width) (sub : ∀ t, S t ∨ T t → D t) :
    (∃ L, Recognizes J L ∧ Separates (Sign D S T true) (Sign D S T false) L) ↔
      Partition J D S T := by
  constructor
  · rintro ⟨L,⟨Q,fin,B,q,e⟩,h⟩
    apply extract_partition (tags J) B q sub
    intro x b s
    rw [e]
    cases b
    · exact iff_of_false (h.2 _ ⟨x,s,rfl⟩) Bool.false_ne_true
    · exact iff_of_true (h.1 _ ⟨x,s,rfl⟩) rfl
  · intro h
    obtain ⟨L,r,e⟩ := partition_evaluator width h
    refine ⟨L true,r true,?_,?_⟩
    · rintro _ ⟨x,s,rfl⟩
      obtain ⟨i,v,t⟩ := e x
      exact (t _).mpr (s i v).symm
    · rintro _ ⟨x,s,rfl⟩ p
      obtain ⟨i,v,t⟩ := e x
      exact Bool.false_ne_true ((s i v).symm.trans ((t _).mp p).symm)

def allowed (S T : Board J → Prop) (b : Bool) (t : Board J) :=
  (S t → b = true) ∧ (T t → b = false)

def leaves (x : FixedTable (larger J) S) (y : FixedTable (larger J) T) (b : Bool) :
    FixedTable (room J) (allowed S T b) := by
  cases b
  · exact fixedChange (raiseNot x) (by simp [allowed])
  · exact fixedChange (raiseNot y) (by simp [allowed])

def signTable (d : FixedTable (larger J) D) (x : FixedTable (larger J) S)
    (y : FixedTable (larger J) T) (b : Bool) :=
  conjoin (forgetBand (formsCode (Nat.succ_le_succ J.both) d))
    (negatePresentation (evaluator (leaves x y) (!b)))

theorem signs_exact (d : FixedTable (larger J) D) (x : FixedTable (larger J) S)
    (y : FixedTable (larger J) T) (dis : ∀ t, S t → ¬ T t) (b : Bool) (t : Board J) :
    Accept (signTable d x y b).test (signTable d x y b).start t ↔ Sign D S T b t := by
  let z := leaves x y
  let B := fun b => (z b).test
  let p := fun b => (z b).start
  let F := evalTest B p (unitTest J) (fun _ => ())
  have e := possible_exact B p (unitTest J) (D := D) dis (fun i => (z i).spec) unit_exact
  rw [(signTable d x y b).spec]
  change (Forms J D t ∧ ¬ Accept F (.inl (!b)) t) ↔ _
  constructor
  · rintro ⟨⟨u,rfl⟩,k⟩
    refine ⟨u,fun i v => ?_,rfl⟩
    by_contra bad
    have h : i = !b := by cases i <;> cases b <;> first | rfl | contradiction
    exact k ((e u _).mpr (h ▸ v))
  · rintro ⟨u,s,rfl⟩
    refine ⟨⟨u,rfl⟩,fun r => ?_⟩
    have bad := s _ ((e u _).mp r)
    cases b <;> contradiction

def boardCode (J : Band) (n : ℕ) :=
  fixedCode (listing (Letter J)) (pad J) (larger J) n

def boardLang (J : Band) (n : ℕ) := fixedLang (listing (Letter J)) (larger J) n

def signedInstance (J : Band) (b : Bool) (z : Trio) :=
  signTable (boardCode J z.1) (boardCode J z.2.1) (boardCode J z.2.2) b

theorem leaf_observed {I X : Type} [Primcodable X] {ι : I → X}
    {P N : I → Board J → Prop} (x : ∀ i, FixedTable (larger J) (P i))
    (y : ∀ i, FixedTable (larger J) (N i))
    {al : Listing (Letter J)} {a : Letter J}
    (s : Observed al a ι (fun i => forgetBand (x i)))
    (t : Observed al a ι (fun i => forgetBand (y i))) (b : Bool) :
    Observed al a ι (fun i => forgetBand (leaves (x i) (y i) b)) := by
  cases b
  · obtain ⟨h,u,c,e⟩ := raised_observed x s
    exact ⟨h,u,c,fun i g => (e i g).trans (by simp [allowed])⟩
  · obtain ⟨h,u,c,e⟩ := raised_observed y t
    exact ⟨h,u,c,fun i g => (e i g).trans (by simp [allowed])⟩

theorem signed_observed (J : Band) (b : Bool) :
    Observed (listing _) (pad J) id (signedInstance J b) := by
  have h := fixed_observed (listing _) (pad J) (larger J) (f := fun z : Trio => z.1) .fst
  have s := fixed_observed (listing _) (pad J) (larger J) (f := fun z : Trio => z.2.1) (fstP .snd)
  have t := fixed_observed (listing _) (pad J) (larger J) (f := fun z : Trio => z.2.2) (sndP .snd)
  unfold signedInstance signTable
  apply observed_and
  · exact forms_observed _ _ h
  · apply observed_neg
    apply evaluator_observed
    exact leaf_observed _ _ s t

end Effective
end Index
