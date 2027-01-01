module
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Computability.Halting
public import Index.SectionTime
@[expose] public section
namespace Index
open Turing PartrecToTM2

theorem pos_binary_size (n : PosNum) :
    (trPosNum n).length ≤ (n : ℕ) ∧ (n : ℕ) < 2^(trPosNum n).length := by
  induction n with
  | one => exact ⟨le_rfl,by decide⟩
  | bit0 n h =>
    have := n.to_nat_pos
    simp only [trPosNum,List.length_cons,PosNum.cast_bit0,pow_succ]
    omega
  | bit1 n h =>
    have := n.to_nat_pos
    simp only [trPosNum,List.length_cons,PosNum.cast_bit1,pow_succ]
    omega

theorem binary_size (n : ℕ) : (trNat n).length ≤ n ∧ n < 2^(trNat n).length := by
  have s : ∀ a : Num, (trNum a).length ≤ (a : ℕ) ∧ (a : ℕ) < 2^(trNum a).length := by
    rintro (_|a)
    · exact ⟨le_rfl,by decide⟩
    · exact pos_binary_size a
  simpa only [trNat,Num.to_of_nat] using s n

theorem pow_computable : Computable (fun n : ℕ => 2^n) := by
  have h : Primrec (fun n : ℕ => (fun z : ℕ => z * 2)^[n] 1) :=
    Primrec.nat_iterate .id (.const 1) ((Primrec.nat_mul.comp .snd (.const 2)).to₂)
  apply Primrec.to_comp
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,pow_succ]

theorem unary_code {f : ℕ → ℕ} (hf : Computable f) :
    ∃ c : ToPartrec.Code, ∀ n, c.eval [n] = Part.some [f n] := by
  have g : Computable (fun v : List.Vector ℕ 1 => f (v.get 0)) :=
    hf.comp (Computable.vector_get.comp .id (.const 0))
  obtain ⟨c,h⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.of_part g.partrec)
  exact ⟨c,fun n => h ⟨[n],rfl⟩⟩

abbrev TrackAlphabet := TM2to1.Γ' K' (fun _ => Γ')

set_option backward.isDefEq.respectTransparency false in
theorem long_track (k : K') {w : List Γ'} {L : ListBlank (K' → Option Γ')}
    (h : L.map (proj (Γ := fun _ => Option Γ') k) = ListBlank.mk ((w.map some).reverse))
    {n : ℕ} (p : n < w.length) :
    (TM2to1.addBottom (Γ := fun _ => Γ') L).nth n ≠ default := by
  have e : ((TM2to1.addBottom (Γ := fun _ => Γ') L).nth n).2 = L.nth n := by
    cases n with
    | zero => rw [TM2to1.addBottom,ListBlank.nth_zero,ListBlank.head_cons,ListBlank.nth_zero]
    | succ n =>
      rw [TM2to1.addBottom,ListBlank.nth_succ,ListBlank.tail_cons,ListBlank.nth_map,
        ListBlank.nth_succ]
  have eq := congrArg (fun a => ListBlank.nth a n) h
  simp only [proj_map_nth,ListBlank.nth_mk,List.getI_eq_getElem?_getD] at eq
  rw [← List.map_reverse,List.getElem?_map,List.getElem?_eq_getElem (by simpa using p)] at eq
  intro bad
  rw [bad] at e
  rw [← e] at eq
  contradiction

set_option backward.isDefEq.respectTransparency false in
theorem long_output {f : ℕ → ℕ} (hf : Computable f) :
    ∃ (G Q : Type) (_ : Fintype G) (_ : Inhabited G) (_ : Inhabited Q)
      (M : TM0.Machine G Q) (S : Finset Q), TM0.Supports M S ∧
        ∀ n, ∃ l : List G, l.length ≤ n+2 ∧ ∃ y ∈ TM0.eval M l, y.nth (f n) ≠ default := by
  obtain ⟨c,h⟩ := unary_code (pow_computable.comp hf)
  let _ : Inhabited Λ' := ⟨trNormal c Cont'.halt⟩
  let _ : Fintype K' := ⟨{.main,.aux,.rev,.stack},by intro x; cases x <;> simp⟩
  let N := TM2to1.tr tr
  let M := TM1to0.tr N
  have s := TM1to0.tr_supports N (TM2to1.tr_supports tr (tr_supports c Cont'.halt))
  refine ⟨TrackAlphabet,_,inferInstance,inferInstance,inferInstance,M,_,s,?_⟩
  intro n
  let v := trList [n]
  let k := K'.main
  let l := TM2to1.trInit (Γ := fun _ => Γ') k v
  have len : l.length ≤ n+2 := by
    unfold l TM2to1.trInit
    dsimp only
    rw [List.length_cons,List.length_tail,List.length_map,List.length_reverse]
    simp only [v,trList,List.length_append,List.length_cons,List.length_nil]
    have := (binary_size n).1
    omega
  have start : TM2.init (Γ := fun _ => Γ') (Λ := Λ') (σ := Option Γ') k v = init c [n] := by
    unfold TM2.init init
    congr 1
    funext i
    cases i <;> rfl
  have fin : trList [2^f n] ∈ TM2.eval tr k v := by
    unfold TM2.eval
    rw [start,tr_eval,h n]
    exact Part.mem_some _
  have dom := (TM2to1.tr_eval_dom tr k v).mpr (Part.dom_iff_mem.mpr ⟨_,fin⟩)
  obtain ⟨y,m⟩ := Part.dom_iff_mem.mp dom
  refine ⟨l,len,y,by rw [TM1to0.tr_eval]; exact m,?_⟩
  obtain ⟨S,L,eq,project,out⟩ := TM2to1.tr_eval tr k v m fin
  rw [← eq]
  apply long_track k (project k)
  rw [out]
  have b := (binary_size (2 ^ f n)).2
  have a : f n < (trNat (2 ^ f n)).length := by
    by_contra! non
    exact Nat.not_le.mpr b (Nat.pow_le_pow_right (by decide) non)
  simp only [trList,List.length_append,List.length_cons,List.length_nil]
  omega

end Index
