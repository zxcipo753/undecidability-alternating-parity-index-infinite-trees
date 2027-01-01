module
public import Index.Window
public import Index.Partition
@[expose] public section
namespace Index
namespace Cost
variable {Q A : Type}

-- Once the counter bound exceeds the two fields, subtract the
-- lengths of the two struck-out prefixes. No fixed bound is imposed.
def equalRest {H : ℕ} (m : Meter H) :=
  m.2.1.val - m.2.2.2.1.val = m.2.2.1.val - m.2.2.2.2.val

def balanced (x : Text Q A) :=
  ∃ N, ∀ H ≥ N, equalRest (x.foldl observe (emptySummary H)).2

theorem meter_limit (i j p q : ℕ) :
    (∃ N, ∀ H ≥ N, equalRest (meter H true i j p q)) ↔ i - p = j - q := by
  simp only [equalRest,meter,capNat]
  constructor
  · rintro ⟨N,h⟩
    specialize h (N+i+j+p+q) (by omega)
    omega
  · exact fun h => ⟨i+j+p+q,fun H l => by omega⟩

theorem balanced_plain (c : Config Q A) (l i a j b : ℕ) :
    balanced (plain c l i a j b) ↔ i = j := by
  simp only [balanced,plain_summary,meter_limit,Nat.sub_zero]

theorem balanced_testing (c : Config Q A) (l i a j b p q : ℕ)
    (u : p ≤ i) (v : q ≤ j) :
    balanced (testing c l i a j b p q) ↔ i - p = j - q := by
  simp only [balanced,testing_summary _ _ _ _ _ _ _ _ _ u v,meter_limit]

theorem balanced_forward {M : MachineRule Q A} {x y : Text Q A}
    (e : Forward M x y) : balanced x ↔ balanced y := by
  cases e with
  | run => simp only [balanced_plain,Nat.add_right_cancel_iff]
  | enter => simp only [balanced_plain,balanced_testing _ _ _ _ _ _ _ _ (Nat.zero_le _)
      (Nat.zero_le _),Nat.sub_zero]
  | tick c l i a j b p q _ u v =>
    rw [balanced_testing _ _ _ _ _ _ _ _ u.le v.le,
      balanced_testing _ _ _ _ _ _ _ _ u v]
    omega

theorem balanced_invariant (M : MachineRule Q A) :
    Invariant Vertex (Starts M) Errors (Edge M) balanced := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨l,a,b,_,rfl⟩
    exact (balanced_plain _ _ _ _ _ _).mpr rfl
  · rintro _ ⟨c,l,i,a,j,b,p,q,_,h,rfl⟩
    rw [balanced_testing _ _ _ _ _ _ _ _ (by omega) (by omega)]
    omega
  · rintro x y _ _ (e|e)
    · exact balanced_forward e
    · exact (balanced_forward e).symm

end Cost
end Index
