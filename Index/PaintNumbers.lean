module
public import Index.SerialPair
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open SyntaxCode Compile Effective Effective.Uniform
variable {V D : Type} (al : Listing A) (dl : Listing D) (H : (A → Bool) → Mu K Bool D Empty)
    (k : ℕ)

def stamp : Action := fun t x y =>
  bif decide (t.1 = 0) then convertAtom al (fun g => relNum dl Empty.elim (H g)) t.2.1
  else bif decide (t.1 = 1) then node 1 t.2.1 0
  else bif decide (t.1 = 2) then node 2 x y
  else bif decide (t.1 = 3) then node 3 x y
  else bif decide (t.1 = 4) then node 4 x t.2.2
  else bif decide (t.1 = 5) then node 5 x t.2.2
  else node 6 (t.2.1 + k) y

theorem stamp_rec : Primrec (compute (stamp al dl H k)) := by
  apply compute_rec
  unfold RecursiveAction stamp convertAtom node
  routine

variable (s : Palette J K) (offset : ∀ c, (s.f c).val = c.val + k)
include offset in
theorem stamp_exact (p : Mu J Bool A V) (e : V → ℕ) (d : ℕ)
    (h : relNum al e p < d) :
    reduceCode (stamp al dl H k) d (relNum al e p) = relNum dl e (paint s H p) := by
  induction p generalizing d with
  | atom g =>
    cases d
    · omega
    · simp [relNum,paint,reduce_step,stamp,convert_exact]
      exact (lift_code dl (H g) Empty.elim Empty.elim e (fun i => i.elim)).symm
  | var =>
    cases d
    · omega
    · simp [relNum,paint,reduce_step,stamp]
  | conj p q i j | disj p q i j =>
    cases d with
    | zero => omega
    | succ d =>
      have u := node_size 2 (relNum al e p) (relNum al e q)
      have v := node_size 3 (relNum al e p) (relNum al e q)
      simp only [relNum] at h
      simp [relNum,paint,reduce_step,stamp,i e d (by omega),j e d (by omega)]
  | dia b p i | box b p i =>
    cases d with
    | zero => omega
    | succ d =>
      have u := node_size 4 (relNum al e p) b.toNat
      have v := node_size 5 (relNum al e p) b.toNat
      simp only [relNum] at h
      simp [relNum,paint,reduce_step,stamp,i e d (by omega)]
  | bind c p i =>
    cases d with
    | zero => omega
    | succ d =>
      have u := node_size 6 c.val (relNum al (SyntaxCode.names e) p)
      simp only [relNum] at h
      simp [relNum,paint,reduce_step,stamp,offset,i (SyntaxCode.names e) d (by omega)]

def topCode (bl : Listing (Bare J)) (m : Ground J K) (n : ℕ) :=
  node 3 (relNum bl Empty.elim (.conj (.atom (fun z => z.1.1)) (.dia false m)))
    (node 2 (relNum bl Empty.elim (J := K) (.atom (fun z => !z.1.1))) (node 4 n 0))

theorem top_rec (bl : Listing (Bare J)) (m : Ground J K) : Primrec (topCode bl m) := by
  unfold topCode node
  routine

include offset in
theorem composite_rec (E : Alphabet (Letter J)) (bl : Listing (Bare J))
    (cl : Listing (Letter (up J) × Bool)) (m : Ground J K)
    (F : (Letter (up J) × Bool → Bool) → Ground J K) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ t : Probe J (Letter (up J)),
      f (relNum cl Empty.elim t) =
        number listUnit Eq (unlabel E (combine m (paint s F t))) := by
  refine ⟨_,(serial_output_rec E bl listUnit Eq K).comp
    ((top_rec bl m).comp (stamp_rec cl bl F k)),fun t => ?_⟩
  rw [← serial_output_exact E bl listUnit Eq,compute,stamp_exact cl bl F k s offset t _ _ (Nat.lt_succ_self _)]
  rfl

end SerialProof
end Index
