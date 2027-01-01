module
public import Index.GeneralModal
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 1500000
variable {J K G : Band} {A V : Type}

abbrev Directional (J : Band) := Mu J Unit Bool Empty

noncomputable def denotes (p : Directional J) (t : Tree Bool) :=
  meaning t (toTree p) Empty.elim []

theorem tree_order (p : Mu J Unit A V) (R : A → A → Prop) :
    (toTree p).ordered R ↔ p.positive R := by
  induction p <;> simp_all [toTree,Modal.ordered,Mu.positive,twins,Bool.forall_bool]

def Definable (J : Band) (b : Bool) (L : Tree Bool → Prop) :=
  ∃ p : Directional J, p.ranked Empty.elim ∧ (b = true → p.positive (· ≤ ·)) ∧ denotes p = L

theorem ordinary_def (L : Tree Bool → Prop) : Definable J false L ↔ Recognizes J L := by
  rw [← modal_iff]
  constructor
  · rintro ⟨p,n,_,rfl⟩
    exact ⟨_,(tree_number _ _).mpr n,fun _ => Iff.rfl⟩
  · rintro ⟨p,n,e⟩
    exact ⟨ofTree p,(tree_number _ _).mp (by rw [roundtrip]; exact n),by simp,
      funext fun t => propext (by rw [denotes,roundtrip]; exact e t)⟩

theorem ordered_def (L : Tree Bool → Prop) : Definable J true L ↔ PositiveLetter J L := by
  constructor
  · rintro ⟨p,n,o,rfl⟩
    obtain ⟨Q,f,B,q,m,k⟩ := from_ordered (· ≤ ·) (toTree p) ((tree_number _ _).mpr n)
      ((tree_order _ _).mpr (o rfl))
    exact ⟨Q,f,B,q,fun r => m r false true (by decide),k⟩
  · intro h
    obtain ⟨p,n,o,e⟩ := positive_modal h
    exact ⟨ofTree p,(tree_number _ _).mp (by rw [roundtrip]; exact n),
      fun _ => (tree_order _ _).mp (by rw [roundtrip]; exact o),
      funext fun t => propext (by rw [denotes,roundtrip]; exact e t)⟩

-- A joint observation has to carry both band coordinates. Its evaluator
-- only needs the parity of the initial priority.
abbrev TreeInput := (z : Input) × {k : ℕ // treeOK (interval z.1) k = true}

def treeArgs (i : TreeInput) := (i.1,i.2.val)

noncomputable def source (i : TreeInput) : Directional (interval i.1.1) :=
  formula (0,i.2)

noncomputable def sourceTest (i : TreeInput) : Presentation (denotes (source i)) :=
  treeTest (0,i.2)

theorem directional_joint : Primrec (fun z : Duo × Graph => directionalEval z.1.1 z.1.2 z.2) := by
  have h : Primrec (fun z : Duo × Graph => decide (z.1.1 % 2 = 0)) := by routine
  apply (h.cond ((directional_rec 0).comp (sndP .fst) .snd)
    ((directional_rec 1).comp (sndP .fst) .snd)).of_eq
  intro z
  unfold directionalEval evaluateAt
  rw [query_shift z.1.1]
  rcases (show z.1.1 % 2 = 0 ∨ z.1.1 % 2 = 1 by omega) with h|h <;> rw [h] <;> rfl

theorem source_observed : Effective.Observed listBool false treeArgs sourceTest := by
  refine ⟨⟨fun z => (compute (action cost) z.2,z.1.1.1,z.1.1.2+2),
    (cost_rec.comp .snd).pair ((fstP (fstP .fst)).pair
      (addP (sndP (fstP .fst)) (.const 2))),fun i => ?_⟩,
    fun z => directionalEval z.1.1.1 z.2,
    (directional_joint.comp (((fstP (fstP (fstP .fst))).pair (sndP .fst)).pair .snd)).to₂,
    fun i g => ?_⟩
  · simp only [sizeOfTest,sourceTest,treeTest,compile_size,treeArgs]
    rw [← (decoded (J := interval i.1.1) (0,i.2)).1,treeNum,compute_exact,tree_size listBool _ Empty.elim]
    rfl
  · change directionalEval (interval i.1.1).lo i.2.val g = true ↔ _
    rw [← (decoded (J := interval i.1.1) (0,i.2)).1]
    exact directional_spec _ _

theorem tree_equivalence (K : Band) :
    ∃ f : Input × ℕ → Bool, Primrec f ∧ ∀ (z : Input) (p : Directional (interval z.1))
      (q : Directional K), treeNum p = z.2 → p.ranked Empty.elim → q.ranked Empty.elim →
        (f (z,treeNum q) = true ↔ denotes q = denotes p) := by
  let T := {x : Input × ℕ // treeOK (interval x.1.1) x.1.2 = true ∧ treeOK K x.2 = true}
  let a : T → TreeInput := fun x => ⟨x.val.1,⟨x.val.1.2,x.property.1⟩⟩
  let b : T → Pair K := fun x => (0,⟨x.val.2,x.property.2⟩)
  have s : Known (fun x : T => x.val) (fun x => treeArgs (a x)) :=
    ⟨_,Primrec.fst.pair (sndP .fst),fun _ => rfl⟩
  have t : Known (fun x : T => x.val) (fun x => pairN (b x)) :=
    ⟨_,(Primrec.const 0).pair .snd,fun _ => rfl⟩
  obtain ⟨f,r,e⟩ := same_rec (observed_pull (tree_observed K) b t)
    (observed_pull source_observed a s)
  refine ⟨f,r,fun z p q h n m => ?_⟩
  let x : T := ⟨(z,treeNum q),(valid_spec _ _ _ _).mpr ⟨p,h,n⟩,
    (valid_spec _ _ _ _).mpr ⟨q,rfl,m⟩⟩
  have v := (iff_of_eq (congrArg (· = true) (e x))).trans (same_language _ _ _)
  have l : source (a x) = p := unique _ _ _ _ ((decoded _).1.trans h.symm)
  have u : formula (b x) = q := unique _ _ _ _ (decoded _).1
  change f (z,treeNum q) = true ↔ ∀ t, denotes (formula (b x)) t ↔ denotes (source (a x)) t at v
  rw [u,l] at v
  exact v.trans (by simp [funext_iff])

def TreeProblem (K : Band) (i : ℕ) :=
  ∃ (J : Band) (p : Directional J), coded listBool (· ≤ ·) p = i ∧
    p.ranked Empty.elim ∧ Definable K false (denotes p)

theorem input_iff (K : Band) (i : ℕ) :
    TreeProblem K i ↔ ∃ z : Input, Effective.Uniform.code z = i ∧
      ∃ p : Directional (interval z.1), treeNum p = z.2 ∧ p.ranked Empty.elim ∧
        Definable K false (denotes p) := by
  constructor
  · rintro ⟨J,p,rfl,h,v⟩
    refine ⟨(coordinates J,treeNum p),rfl,?_⟩
    dsimp only
    rw [reconstruct]
    exact ⟨p,rfl,h,v⟩
  · rintro ⟨⟨⟨l,w⟩,k⟩,rfl,p,h,n,v⟩
    refine ⟨_,p,?_,n,v⟩
    change treeNum p = k at h
    simp only [coded,coordinates,interval,Nat.add_sub_cancel]
    exact congrArg (fun x : ℕ => Effective.Uniform.code ((l,w),x)) h

theorem tree_re (K : Band) : REPred (TreeProblem K) := by
  obtain ⟨f,r,e⟩ := tree_equivalence K
  let test := fun (z : Input) (k : ℕ) => treeOK (interval z.1) z.2 && treeOK K k && f (z,k)
  have c : Primrec₂ test :=
    (andP (andP ((joint_check listBool (· ≤ ·)).comp .fst)
      ((check_rec listBool (· ≤ ·) K false).comp .snd)) r).to₂
  apply search_re (f := fun i k => decide (Effective.Uniform.code (unpackN (T := Input) i) = i) &&
    test (unpackN i) k) (andP (eqP (codeP (unpackP .fst)) .fst) (c.comp (unpackP .fst) .snd)).to₂
  intro i
  rw [input_iff]
  simp only [test,treeOK,Bool.and_eq_true,decide_eq_true_eq,valid_spec]
  constructor
  · rintro ⟨_,h,⟨⟨p,v,n⟩,q,rfl,m⟩,s⟩
    exact ⟨_,h,p,v,n,q,m,by simp,(e _ _ _ v n m).mp s⟩
  · rintro ⟨z,rfl,p,v,n,q,m,_,w⟩
    refine ⟨treeNum q,by rw [unpack_code],?_⟩
    rw [unpack_code]
    exact ⟨⟨⟨p,v,n⟩,q,rfl,m⟩,(e z p q v n m).mpr w⟩

theorem tree_complete (width : 3 ≤ J.width) : Complete (TreeProblem J) := by
  have hard : ∀ P : ℕ → Prop, REPred P → P ≤₀ TreeProblem J := by
    intro P hp
    obtain ⟨g,c,t⟩ := width_hard width P hp
    obtain ⟨u,r,h⟩ := tree_output (larger J)
    have k : Primrec (fun x : ℕ => Effective.Uniform.code (coordinates (larger J),x)) := by routine
    refine ⟨_,k.to_comp.comp (r.comp (Computable.fst.comp c)),fun i => ?_⟩
    obtain ⟨a,v,n,w⟩ := h _ (t i).1.1
    have ok := (tree_number _ _).mp n
    have eq : denotes a = meaningOf listBool (g i).1 := funext fun x => propext (w x)
    have y := (t i).2.1.trans (two_widths (t i).1.1 (t i).1.2.2.2.1).1
    have m : P i ↔ Definable J false (denotes a) := by rw [ordinary_def,eq]; exact y
    rw [← v]
    refine m.trans ⟨fun s => ⟨_,a,rfl,ok,s⟩,?_⟩
    rintro ⟨I,b,eb,_,d⟩
    obtain rfl := coded_unique listBool (· ≤ ·) b a eb
    obtain rfl := unique listBool (· ≤ ·) b a (congrArg Prod.snd (code_inj eb))
    exact d
  exact ⟨tree_re J,hard,hard_undecidable hard⟩

end SyntaxCode
end Index
