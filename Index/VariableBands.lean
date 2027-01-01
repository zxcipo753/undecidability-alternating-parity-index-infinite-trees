module
public import Index.BinaryCompleteness
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 450000
variable {J K : Band} {A V X I : Type}

def interval (v : Duo) : Band := ⟨v.1,v.2+2,by omega⟩
def coordinates (J : Band) := (J.lo,J.width-2)

theorem reconstruct (J : Band) : interval (coordinates J) = J := by
  obtain ⟨l,w,h⟩ := J
  simp only [interval,coordinates,Nat.sub_add_cancel h]

theorem even_shift (j k : ℕ) :
    EvenP (j + k) = EvenP (j % 2 + k) := by
  unfold EvenP
  have e : (j+k)%2 = (j%2+k)%2 := by omega
  rw [e]

theorem answer_shift (j : ℕ) : answer j = answer (j%2) := by
  funext m q r
  unfold answer
  dsimp only
  simp only [even_shift j]

theorem query_shift (j : ℕ) : query j = query (j%2) := by
  unfold query
  rw [answer_shift j]

def encodedEval (m : Model) (i x : ℕ) :=
  let p : Duo := unpackN i
  evaluateAt p.1 m p.2 x

theorem encoded_rec :
    Primrec (fun z : Model × ℕ × ℕ => encodedEval z.1 z.2.1 z.2.2) := by
  have v : Primrec (fun z : Model × ℕ × ℕ => (unpackN z.2.1 : Duo)) := unpackP (fstP .snd)
  have s := Primrec.fst.pair ((sndP v).pair (sndP .snd))
  apply ((eqP (modP (fstP v) (.const 2)) (.const 0)).cond
    ((evaluate_rec 0).comp s) ((evaluate_rec 1).comp s)).of_eq
  intro z
  let j := (unpackN (T := Duo) z.2.1).1
  unfold encodedEval evaluateAt
  dsimp only
  rw [query_shift (unpackN (T := Duo) z.2.1).1]
  rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with h|h <;> unfold j at h <;> rw [h] <;> rfl

variable (al : Listing A) (a : A) (R : A → A → Prop)

theorem checks_joint (binary : Bool) :
    Primrec (fun z : Duo × Duo × ℕ => checksAt al a binary z.1.1 z.2.1.1 z.1.2 z.2.1.2 z.2.2) := by
  have h := checks_generic al a binary al.states.length encodedEval encodedEval encoded_rec encoded_rec
  have g : Primrec (fun z : Duo × Duo × ℕ => (Effective.Uniform.code z.1,Effective.Uniform.code z.2.1,z.2.2)) := by routine
  apply (h.comp g).of_eq
  intro z
  simp only [encodedEval,unpack_code]
  rfl

abbrev Input := Duo × ℕ

theorem joint_implication (binary : Bool) :
    Primrec (fun z : Input × Input =>
      impliesN al a binary (interval z.1.1) (interval z.2.1) z.1.2 z.2.2) := by
  unfold impliesN
  apply allP
  · exact rangeP (addP (ceiling_rec.comp (cost_rec.comp (sndP .fst))
      (cost_rec.comp (sndP .snd))) (.const 1))
  have w : Primrec (fun z : Input × Input =>
      (unionBand (interval z.1.1) (up (interval z.2.1))).width) := by
    unfold interval unionBand up
    dsimp only
    program
  have g : Primrec (fun z : (Input × Input) × ℕ =>
      ((z.1.1.1.1,z.1.1.2),(z.1.2.1.1,z.1.2.2),
        witnessSize z.2 (unionBand (interval z.1.1.1) (up (interval z.1.2.1))).width)) := by
    program
    exact witness_rec.comp .snd (w.comp .fst)
  exact (checks_joint al a binary).comp g

theorem symmetrize (f : Band → Band → ℕ → ℕ → Bool)
    (h : Primrec (fun z : Input × Input =>
      f (interval z.1.1) (interval z.2.1) z.1.2 z.2.2)) :
    Primrec (fun z : Input × Input =>
      f (interval z.1.1) (interval z.2.1) z.1.2 z.2.2 &&
      f (interval z.2.1) (interval z.1.1) z.2.2 z.1.2) :=
  andP h (h.comp (Primrec.snd.pair .fst))

theorem joint_equivalence (binary : Bool) :
    Primrec (fun z : Input × Input =>
      equivalentN al a binary (interval z.1.1) (interval z.2.1) z.1.2 z.2.2) :=
  symmetrize (impliesN al a binary) (joint_implication al a binary)

theorem joint_check :
    Primrec (fun z : Input => valid al R (interval z.1) z.2) := by
  have g : Primrec₂ (fun (v : Duo) (z : ℕ × List Entry) => grow al R (interval v) z.1 z.2) := by
    unfold Primrec₂ grow interval ref fork unary capture node
    dsimp only
    routine
  have h : Primrec₂ (fun v => stage al R (interval v)) :=
    Primrec.nat_rec (.const []) g
  have c : Primrec (fun z : Input => candidates al R (interval z.1) false (z.2+1)) := by
    apply mapP _ (fstP .snd)
    exact filterP (h.comp .fst (addP .snd (.const 1))) (by program)
  exact hasP c .snd

noncomputable def coded (p : Mu J Unit A Empty) :=
  Effective.Uniform.code (coordinates J,number al R p)

def GeneralIndex (binary fin : Bool) (K : Band) (i : ℕ) :=
  ∃ (J : Band) (p : Mu J Unit A Empty), coded al R p = i ∧ p.ranked Empty.elim ∧
    Expressible R binary fin K false p

theorem coded_unique (p : Mu J Unit A Empty) (q : Mu K Unit A Empty)
    (h : coded al R p = coded al R q) : J = K := by
  have e := congrArg Prod.fst (code_inj h)
  exact (reconstruct J).symm.trans ((congrArg interval e).trans (reconstruct K))

theorem general_membership (binary fin : Bool) (K : Band) (p : Mu J Unit A Empty)
    (n : p.ranked Empty.elim) :
    GeneralIndex al R binary fin K (coded al R p) ↔ Expressible R binary fin K false p := by
  constructor
  · rintro ⟨I,q,e,_,h⟩
    obtain rfl := coded_unique al R q p e
    obtain rfl := unique al R q p (congrArg Prod.snd (code_inj e))
    exact h
  · exact fun h => ⟨J,p,rfl,n,h⟩

end SyntaxCode
end Index
