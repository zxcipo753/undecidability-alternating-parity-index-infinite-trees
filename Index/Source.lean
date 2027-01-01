module
public import Index.Choice
public import Mathlib.Computability.Reduce
@[expose] public section
namespace Index
open Turing PartrecToTM2
variable {G Q : Type} [Inhabited G] [Inhabited Q] {M : TM0.Machine G Q} {S : Finset Q}

theorem load_iff (h : TM0.Supports M S) (l : List G) :
    Halts (loader (foldMachine h) l) ↔ (TM0.eval M l).Dom := by
  let B := loader (foldMachine h) l
  constructor
  · rintro ⟨n,dead⟩
    by_contra no
    have step : ∀ c, StateTransition.Reaches (TM0.step M) (TM0.init l) c →
        ∃ d, TM0.step M c = some d := by
      intro c t
      cases e : TM0.step M c with
      | some d => exact ⟨d,rfl⟩
      | none =>
        exact False.elim (no (Part.dom_iff_mem.mpr ⟨_,(Part.mem_map_iff _).mpr
          ⟨c,StateTransition.mem_eval.mpr ⟨t,e⟩,rfl⟩⟩))
    obtain ⟨p,m,j,init⟩ := simulate_reaches h l (d := TM0.init l) .refl
    have live : ∀ i, ∃ c, StateTransition.Reaches (TM0.step M) (TM0.init l) c ∧
        ∃ (u : ℤ) (k : c.q ∈ S), computation B (j+i) = some (running l (foldedConfig u c k)) := by
      intro i
      induction i with
      | zero => exact ⟨_,.refl,p,m,init⟩
      | succ i ih =>
        obtain ⟨c,t,u,k,atC⟩ := ih
        obtain ⟨d,e⟩ := step c t
        obtain ⟨w,s,z⟩ := fold_step h k e u
        refine ⟨d,.tail t e,w,s,?_⟩
        change (computation B (j+i)).bind (stepConfig B) = _
        rw [atC,Option.bind_some]
        unfold B
        rw [loader_step,z]
        rfl
    obtain ⟨_,_,_,_,liveN⟩ := live n
    have endN : computation B (j+n) = none := dead_stays dead (by omega)
    rw [liveN] at endN
    contradiction
  · intro dom
    obtain ⟨_,m⟩ := Part.dom_iff_mem.mp dom
    obtain ⟨d,u,rfl⟩ := (Part.mem_map_iff _).mp m
    obtain ⟨r,e⟩ := StateTransition.mem_eval.mp u
    obtain ⟨a,v,hv⟩ := simulate_reaches h l r
    exact occurs_end hv (by rw [loader_step,fold_stop h v e]; rfl)

def unaryIndex (a : ℕ) : Part ℕ := Nat.rfind (fun i => Part.some (2^i == a))

theorem unary_index_part : Partrec unaryIndex := by
  have e : Computable (fun z : ℕ × ℕ => 2^z.2 == z.1) :=
    Primrec.beq.to_comp.comp (pow_computable.comp .snd) .fst
  exact Partrec.rfind e.partrec.to₂

theorem unary_index_pow (n : ℕ) : unaryIndex (2^n) = Part.some n := by
  obtain ⟨m,h,_⟩ := Nat.rfind_min' (p := fun i => 2^i == (2^n : ℕ)) (m := n) (by simp)
  have e : 2^m = (2^n : ℕ) := by simpa using Nat.rfind_spec h
  have eq := Nat.pow_right_injective (a := 2) (by decide) e
  subst m
  exact Part.eq_some_iff.mpr h

theorem unary_stack (n : ℕ) : trNat (2^n) = List.replicate n Γ'.bit0 ++ [Γ'.bit1] := by
  suffices ∃ p : PosNum, (p : ℕ) = 2^n ∧ trPosNum p = List.replicate n Γ'.bit0 ++ [Γ'.bit1] by
    obtain ⟨p,e,h⟩ := this
    rw [trNat,← e,← Num.cast_pos,Num.of_to_nat,trNum]
    exact h
  induction n with
  | zero => exact ⟨.one,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨p,e,h⟩ := ih
    refine ⟨p.bit0,?_,?_⟩
    · rw [PosNum.cast_bit0,e,pow_succ,mul_two]
    · rw [trPosNum,h,List.replicate_succ,List.cons_append]

def inputWord (n : ℕ) : List TrackAlphabet := TM2to1.trInit (Γ := fun _ => Γ') K'.main (trList [2^n])

theorem input_unary : ∃ a b c : TrackAlphabet, ∀ n, inputWord n = a :: b :: List.replicate n c := by
  let f := fun z : Γ' => Function.update (fun _ : K' => (none : Option Γ')) K'.main (some z)
  refine ⟨(true,f .cons),(false,f .bit1),(false,f .bit0),?_⟩
  intro n
  simp only [inputWord,TM2to1.trInit,trList,unary_stack,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.reverse_replicate,List.cons_append,
    List.nil_append]
  change (true,f .cons) :: (false,f .bit1) ::
    (List.replicate n Γ'.bit0).map (fun z => (false,f z)) = _
  rw [List.map_replicate]
  rfl

theorem unary_program (p : ℕ → Prop) (hp : REPred p) :
    ∃ c : ToPartrec.Code, ∀ n, (c.eval [2^n]).Dom ↔ p n := by
  let f := fun n => Part.assert (p n) (fun _ => Part.some ())
  have hf : Partrec f := hp
  let a := fun n => (f n).map (fun _ => 0 : Unit → ℕ)
  have ha : Partrec a := hf.map (Computable.const 0).to₂
  let b := fun n => (unaryIndex n).bind a
  have hb : Partrec b := unary_index_part.bind (ha.comp .snd).to₂
  have g : Partrec (fun v : List.Vector ℕ 1 => b (v.get 0)) :=
    hb.comp (Computable.vector_get.comp .id (.const 0))
  obtain ⟨c,h⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_part g)
  refine ⟨c,fun n => ?_⟩
  have e : c.eval [2^n] = pure <$> b (2^n) := h ⟨[2^n],rfl⟩
  rw [e]
  unfold b
  rw [unary_index_pow,Part.bind_some]
  change (∃ _ : p n, True) ↔ p n
  simp

theorem unary_compiler (p : ℕ → Prop) (hp : REPred p) :
    ∃ (Y R : Type) (_ : Fintype Y) (_ : Inhabited Y) (_ : Fintype R)
      (B : MachineRule R (Sheet Y)) (a b c : Y),
      ∀ n, Halts (loader B (a :: b :: List.replicate n c)) ↔ p n := by
  obtain ⟨code,eq⟩ := unary_program p hp
  let _ : Inhabited Λ' := ⟨trNormal code Cont'.halt⟩
  let _ : Fintype K' := ⟨{.main,.aux,.rev,.stack},by intro x; cases x <;> simp⟩
  let N := TM2to1.tr tr
  let T := TM1to0.tr N
  have h := TM1to0.tr_supports N (TM2to1.tr_supports tr (tr_supports code Cont'.halt))
  obtain ⟨a,b,c,word⟩ := input_unary
  refine ⟨TrackAlphabet,_,inferInstance,inferInstance,inferInstance,foldMachine h,a,b,c,?_⟩
  intro n
  let v := trList [2^n]
  let k := K'.main
  have start : TM2.init (Γ := fun _ => Γ') (Λ := Λ') (σ := Option Γ') k v = init code [2^n] := by
    unfold TM2.init init
    congr 1
    funext i
    cases i <;> rfl
  rw [← word,load_iff,TM1to0.tr_eval]
  refine (TM2to1.tr_eval_dom tr k v).trans ?_
  unfold TM2.eval
  rw [start,tr_eval]
  exact eq n

open Nat.Partrec.Code

def runUniversal (n : ℕ) : Part ℕ :=
  eval (Denumerable.ofNat Nat.Partrec.Code (Nat.unpair n).1) (Nat.unpair n).2

theorem universal_part : Partrec runUniversal :=
  eval_part.comp ((Computable.ofNat _).comp (Computable.fst.comp Primrec.unpair.to_comp))
    (Computable.snd.comp Primrec.unpair.to_comp)

theorem universal_hard (p : ℕ → Prop) (hp : REPred p) :
    p ≤₀ (fun n => (runUniversal n).Dom) := by
  let f := fun n => Part.assert (p n) (fun _ => Part.some ())
  have hf : Partrec f := hp
  have hn : Partrec (fun n => (f n).map (fun _ => (0 : ℕ))) := hf.map (Computable.const 0).to₂
  obtain ⟨c,e⟩ := exists_code.mp (Partrec.nat_iff.mp hn)
  refine ⟨fun n => Nat.pair (Encodable.encode c) n,Primrec₂.natPair.to_comp.comp (.const _) .id,?_⟩
  intro n
  simp only [runUniversal,Nat.unpair_pair,Denumerable.ofNat_encode,e]
  change p n ↔ ∃ _ : p n, True
  simp

theorem universal_undecidable : ¬ ComputablePred (fun n => (runUniversal n).Dom) := by
  intro d
  apply ComputablePred.halting_problem 0
  apply ComputablePred.computable_of_manyOneReducible _ d
  refine ⟨fun c => Nat.pair (Encodable.encode c) 0,
    Primrec₂.natPair.to_comp.comp .encode (.const _),fun c => ?_⟩
  simp only [runUniversal,Nat.unpair_pair,Denumerable.ofNat_encode]

-- A single finite controller and fixed input alphabet suffice. The
-- only changing program fragment writes a, b and n copies of c, then
-- returns to the marked origin on an initially blank one-sided tape.
theorem blank_source_complete :
    ∃ (Y R : Type) (_ : Fintype Y) (_ : Inhabited Y) (_ : Fintype R)
      (B : MachineRule R (Sheet Y)) (a b c : Y),
      let H := fun n => Halts (loader B (a :: b :: List.replicate n c))
      REPred H ∧ ¬ ComputablePred H ∧ ∀ p : ℕ → Prop, REPred p → p ≤₀ H := by
  obtain ⟨Y,R,i,j,k,B,a,b,c,h⟩ := unary_compiler _ universal_part.dom_re
  refine ⟨Y,R,i,j,k,B,a,b,c,?_⟩
  have e := funext (fun n => propext (h n))
  change REPred (fun n => Halts (loader B (a :: b :: List.replicate n c))) ∧ _
  simp only [e]
  exact ⟨universal_part.dom_re,universal_undecidable,universal_hard⟩

end Index
