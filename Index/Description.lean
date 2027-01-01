module
public import Index.Unbounded
@[expose] public section
namespace Index

def packDigits (base : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::l => x + base * packDigits base l

theorem digits_bound (a : ℕ) (l : List ℕ) (h : ∀ i ∈ l, i < a) :
    packDigits a l < a^l.length := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x l ih =>
    have m := Nat.mul_le_mul_left a (ih (fun i p => h i (List.mem_cons_of_mem _ p)))
    rw [Nat.mul_succ] at m
    rw [List.length_cons,pow_succ',packDigits]
    have := h x List.mem_cons_self
    omega

def motion : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

variable {Q G : Type} [Fintype Q] [Fintype G]
abbrev Naming (Q : Type) [Fintype Q] := Q ≃ Fin (Fintype.card Q)

def tripleDigits (u : Naming Q) (v : Naming G) : Option (Q × G × Option Bool) → List ℕ
  | none => [0,0,0]
  | some (q,g,d) => [(u q).val+1,(v g).val,motion d]

def entries (M : MachineRule Q G) (u : Naming Q) (v : Naming G) :=
  ((List.finRange (Fintype.card Q)).map u.symm).flatMap (fun q =>
    ((List.finRange (Fintype.card G)).map v.symm).map (M.rule q))

theorem entries_size (M : MachineRule Q G) (u : Naming Q) (v : Naming G) :
    (entries M u v).length = Fintype.card Q * Fintype.card G := by
  let a := (List.finRange (Fintype.card Q)).map u.symm
  let b := (List.finRange (Fintype.card G)).map v.symm
  have h : ∀ l : List Q, (l.flatMap (fun q => b.map (M.rule q))).length = l.length * b.length := by
    intro l
    induction l with
    | nil => simp
    | cons q l ih => simp [ih,Nat.succ_mul,Nat.add_comm]
  simpa only [entries,a,b,List.length_map,List.length_finRange] using h a

-- The first four digits give the two cardinalities, initial state and
-- blank symbol. Each state-symbol pair then contributes three digits.
def machineDigits (M : MachineRule Q G) (u : Naming Q) (v : Naming G) : List ℕ :=
  Fintype.card Q :: Fintype.card G :: (u M.initial).val :: (v M.zero).val ::
    (entries M u v).flatMap (tripleDigits u v)

def description (n : ℕ) (M : MachineRule Q G) (u : Naming Q) (v : Naming G) :=
  (n,packDigits (n+4) (machineDigits M u v))

def codeLimit (n : ℕ) := (n+4)^(n*n*3+4)

theorem limit_computable : Computable codeLimit :=
  (pow_variable.comp (Primrec.nat_add.comp .id (.const 4))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp .id .id) (.const 3))
      (.const 4))).to_comp

theorem description_bound {n : ℕ} (M : MachineRule Q G) (u : Naming Q) (v : Naming G)
    (q : Fintype.card Q ≤ n) (g : Fintype.card G ≤ n) :
    (description n M u v).2 < codeLimit n := by
  have size : ∀ l, (List.flatMap (tripleDigits u v) l).length = l.length * 3 := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => cases x <;> simp [tripleDigits,ih,Nat.succ_mul]
  have cap : (machineDigits M u v).length ≤ n*n*3+4 := by
    simp only [machineDigits,List.length_cons,size,entries_size]
    have := Nat.mul_le_mul q g
    omega
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega : 0 < n+4) cap)
  apply digits_bound
  intro i h
  simp only [machineDigits,List.mem_cons,List.mem_flatMap] at h
  rcases h with rfl|rfl|rfl|rfl|⟨z,_,e⟩
  · omega
  · omega
  · omega
  · omega
  cases z with
  | none => simp [tripleDigits] at e; omega
  | some z =>
    rcases z with ⟨x,y,d⟩
    have bound : motion d ≤ 2 := by cases d with
      | none => decide
      | some b => cases b <;> decide
    simp [tripleDigits] at e
    omega

end Index
