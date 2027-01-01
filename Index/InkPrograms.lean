module
public import Index.InkPrefix
@[expose] public section
namespace Index
namespace Cost
open Compile Effective
open scoped Classical
set_option maxHeartbeats 1200000
variable {J K : Band} {R I X : Type} [Primcodable X] {ι : I → X}
    {al : Listing (Ink J R)} {a : Ink J R}

def ink_semanticsFront (J : Band) (R : Type) : Front (room J) (Ink J R) EvalCore Bool :=
  let T := Cost.evalTest (fun _ => letter_test (room J) (fun _ : Ink J R => True))
    (fun _ => ()) (unitTest J) (fun _ => ())
  ⟨fun c x P => T.delta (evalIn c) x (fun z => P (z.1,evalPort z.2.1,z.2.2)),
    fun _ _ _ _ h => T.mono _ _ _ _ (fun _ => h _)⟩

variable {S : Bool → Type}

theorem ink_semantics_link (B : ∀ b, Test (room J) (Ink J R) (S b)) (p : ∀ b, S b) :
    linked (ink_semanticsFront J R) (Cost.evalTest B p (unitTest J) (fun _ => ())) evalIn
      (fun b => .inr (.inl ⟨b,p b⟩)) := by
  rintro (b | z) x P
  · exact Iff.rfl
  · cases z <;> exact Iff.rfl

theorem ink_semantics_leaf (B : ∀ b, Test (room J) (Ink J R) (S b)) (p : ∀ b, S b)
    (b : Bool) (t : Page J R) :
    Accept (Cost.evalTest B p (unitTest J) (fun _ => ())) (.inr (.inl ⟨b,p b⟩)) t ↔
      Accept (B b) (p b) t :=
  embed (H := run (Cost.evalTest B p (unitTest J) (fun _ => ())) t) (run_bound (B b) t)
    (fun z => (z.1,.inr (.inl ⟨b,z.2⟩))) (by rintro ⟨u,v⟩ ⟨w,y⟩; simp)
    (fun _ _ => Iff.rfl) ([],p b)

noncomputable def ink_evaluator {L : Bool → Page J R → Prop} (x : ∀ b, FixedTable (room J) (L b)) (s : Bool) :=
  present (evalListing (fun b => (x b).states))
    (B := Cost.evalTest (fun b => (x b).test) (fun b => (x b).start) (unitTest J) (fun _ => ()))
    ⟨fun q a w => decide ((Cost.evalTest (fun b => (x b).test) (fun b => (x b).start)
        (unitTest J) (fun _ => ())).delta q a (fun z => w z = true)),fun _ _ _ => decide_eq_true_iff⟩ (.inl s)

theorem ink_eval_size {L : Bool → Page J R → Prop} (x : ∀ b, FixedTable (room J) (L b)) (s : Bool) :
    count (ink_evaluator x s).states =
      2 + (count (x false).states + count (x true).states +
        (Fintype.card GameNode + 2 * Fintype.card GameNode)) := by
  let _ := fun b => enumerated (x b).states
  let S := fun b => (x b).State
  let _ : ∀ b, Fintype (S b) := fun b => enumerated (x b).states
  let e : Sigma S ≃ (S false ⊕ S true) :=
    ⟨fun z => match z with
      | ⟨false,q⟩ => .inl q
      | ⟨true,q⟩ => .inr q,
      Sum.elim (Sigma.mk false) (Sigma.mk true),
      by rintro ⟨_|_,q⟩ <;> rfl,by rintro (q|q) <;> rfl⟩
  have t : Fintype.card (Sigma S) = Fintype.card (S false) + Fintype.card (S true) :=
    (Fintype.card_congr e).trans Fintype.card_sum
  change count (evalListing (X := S) (fun b => (x b).states)) = _
  simp only [evalListing,count_eq,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,t]
  rfl

theorem ink_evaluator_observed {L : I → Bool → Page J R → Prop}
    (x : ∀ i b, FixedTable (room J) (L i b))
    (h : ∀ b, Effective.Observed al a ι (fun i => forgetBand (x i b))) (s : Bool) :
    Effective.Observed al a ι (fun i => ink_evaluator (x i) s) := by
  classical
  constructor
  · let m := Fintype.card GameNode
    have p : Primrec (fun u : Effective.Shape × Effective.Shape =>
        (2+(u.1.1 + u.2.1 + (m + 2*m)),u.1.2)) := by program
    obtain ⟨f,c,e⟩ := known_map (known_pair (h false).1 (h true).1) p
    exact ⟨f,c,fun i => by rw [e]; dsimp only [sizeOfTest]; rw [ink_eval_size]; rfl⟩
  · let cl : Listing EvalCore := ⟨Finset.univ.toList,by simp,inferInstance⟩
    let B := fun i b => (x i b).test
    let p := fun i b => (x i b).start
    exact read_front al a (ink_semanticsFront J R) cl (ι := ι) (L := L)
      (fun i => ink_semantics_link (B i) (p i))
      (fun i b t => (ink_semantics_leaf (B i) (p i) b t).trans ((x i b).spec t))
      (fun b => (h b).2) (.inl s)

theorem ink_raised_observed {L : I → Page J R → Prop} (x : ∀ i, FixedTable K (L i))
    (h : Effective.Observed al a ι (fun i => forgetBand (x i))) :
    Effective.Observed al a ι (fun i => forgetBand (raiseNot (x i))) := by
  have p : Primrec (fun u : Effective.Shape => (u.1,K.lo,(larger K).width)) := by program
  exact ⟨known_map h.1 p,(observed_neg h).2⟩

variable {D T : Page J R → Prop}

def ink_allowed (S T : Page J R → Prop) (b : Bool) (t : Page J R) :=
  (S t → b = true) ∧ (T t → b = false)

def ink_leaves {S : Page J R → Prop} (x : FixedTable (larger J) S) (y : FixedTable (larger J) T) (b : Bool) :
    FixedTable (room J) (ink_allowed S T b) := by
  cases b
  · exact fixedChange (raiseNot x) (by simp [ink_allowed])
  · exact fixedChange (raiseNot y) (by simp [ink_allowed])

theorem ink_leaf_observed {I X : Type} [Primcodable X] {ι : I → X}
    {P N : I → Page J R → Prop} (x : ∀ i, FixedTable (larger J) (P i))
    (y : ∀ i, FixedTable (larger J) (N i))
    {al : Listing (Ink J R)} {a : Ink J R}
    (s : Effective.Observed al a ι (fun i => forgetBand (x i)))
    (t : Effective.Observed al a ι (fun i => forgetBand (y i))) (b : Bool) :
    Effective.Observed al a ι (fun i => forgetBand (ink_leaves (x i) (y i) b)) := by
  cases b
  · obtain ⟨h,u,c,e⟩ := ink_raised_observed x s
    exact ⟨h,u,c,fun i g => (e i g).trans (by simp [ink_allowed])⟩
  · obtain ⟨h,u,c,e⟩ := ink_raised_observed y t
    exact ⟨h,u,c,fun i g => (e i g).trans (by simp [ink_allowed])⟩


end Cost
end Index
