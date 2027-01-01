module
public import Index.Simulate
@[expose] public section
namespace Index

-- For a fixed program the size of the loader grows at most linearly
-- in the input. Its final configuration witnesses the lower bound.
theorem unbounded_running_time (f : ℕ → ℕ) (hf : Computable f) :
    ∃ (n : ℕ) (Q G : Type) (_ : Fintype Q) (_ : Fintype G) (M : MachineRule Q G),
      Fintype.card Q ≤ n ∧ Fintype.card G ≤ n ∧ Halts M ∧ computation M (f n) ≠ none := by
  let g := fun n => f (n+n)+f (n+n)+2
  have cg : Computable g := by
    have a := hf.comp (Primrec.nat_add.comp .id .id).to_comp
    exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp a a) (.const 2)
  obtain ⟨G,Q,fin,ig,iq,M,S,h,v⟩ := long_output cg
  let n := 4 + 2*S.card + Fintype.card (Sheet G)
  obtain ⟨l,size,y,mem,far⟩ := v n
  obtain ⟨halt,limit⟩ := slow_blank h l mem far
  refine ⟨n+n,_,_,inferInstance,inferInstance,loader (foldMachine h) l,?_,?_,halt,?_⟩
  · simp only [Load,Fintype.card_sum,Fintype.card_option,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
    unfold n at *
    omega
  · unfold n
    omega
  · intro dead
    have e := limit (f (n+n)) dead
    unfold g at e
    omega

def runningMax (f : ℕ × ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => max (f (n,j)) (runningMax f n j)

theorem running_bound (f : ℕ × ℕ → ℕ) (n i j : ℕ) (h : i < j) :
    f (n,i) ≤ runningMax f n j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [runningMax]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with l|rfl
    · exact (ih l).trans (le_max_right _ _)
    · exact le_max_left _ _

theorem running_computable {f : ℕ × ℕ → ℕ} (h : Computable f) {k : ℕ → ℕ}
    (c : Computable k) : Computable (fun n => runningMax f n (k n)) := by
  have a : Computable (fun y : ℕ × ℕ × ℕ => f (y.1,y.2.1)) :=
    h.comp (Computable.fst.pair (Computable.fst.comp Computable.snd))
  have b : Computable (fun y : ℕ × ℕ × ℕ => y.2.2) := Computable.snd.comp Computable.snd
  have z : Computable₂ (fun n (p : ℕ × ℕ) => max (f (n,p.1)) p.2) :=
    (Primrec.nat_max.to_comp.comp a b).to₂
  apply (Computable.nat_rec c (.const 0) z).of_eq
  intro n
  induction k n with
  | zero => rfl
  | succ j ih => exact congrArg (max (f (n,j))) ih

theorem pow_variable : Primrec₂ (fun a b : ℕ => a^b) := by
  have e : Primrec (fun p : ℕ × ℕ => (fun z => z*p.1)^[p.2] 1) :=
    Primrec.nat_iterate .snd (.const 1) ((Primrec.nat_mul.comp .snd (Primrec.fst.comp .fst)).to₂)
  change Primrec (fun p : ℕ × ℕ => p.1 ^ p.2)
  apply e.of_eq
  rintro ⟨a,b⟩
  change (fun z => z*a)^[b] 1 = a^b
  induction b with
  | zero => rfl
  | succ b ih => rw [Function.iterate_succ_apply',ih,pow_succ]

end Index
