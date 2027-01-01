module
public import Index.ClockFormula
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open SyntaxCode Effective Effective.Uniform
variable {D V : Type} [Fintype D]

def reflectCode (al : Listing A) : Action := fun t x y =>
  bif decide (t.1 = 0) then convertAtom al (fun g =>
    node 0 (letterId (listBits al) (fun a => !(g a))) 0) t.2.1
  else bif decide (t.1 = 1) then node 1 t.2.1 0
  else bif decide (t.1 = 2) then node 3 x y
  else bif decide (t.1 = 3) then node 2 x y
  else bif decide (t.1 = 4) then node 5 x t.2.2
  else bif decide (t.1 = 5) then node 4 x t.2.2
  else node 6 t.2.1 y

theorem reflect_rec (al : Listing A) : Primrec (compute (reflectCode al)) := by
  apply compute_rec
  unfold RecursiveAction reflectCode convertAtom node
  routine

theorem reflect_exact (al : Listing A) (p : Mu (up J) Bool A V) (e : V → ℕ) (k : ℕ)
    (h : relNum al e p < k) :
    reduceCode (reflectCode al) k (relNum al e p) = relNum al e (invert p) := by
  induction p generalizing k with
  | atom | var =>
    cases k
    · omega
    · simp [relNum,reduce_step,reflectCode,invert,convert_exact]
  | conj p q i j | disj p q i j =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 2 (relNum al e p) (relNum al e q)
      have v := node_size 3 (relNum al e p) (relNum al e q)
      simp only [relNum] at h
      simp [relNum,reduce_step,reflectCode,invert,i e k (by omega),j e k (by omega)]
  | dia d p i | box d p i =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 4 (relNum al e p) d.toNat
      have v := node_size 5 (relNum al e p) d.toNat
      simp only [relNum] at h
      simp [relNum,reduce_step,reflectCode,invert,i e k (by omega)]
  | bind c p i =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 6 c.val (relNum al (SyntaxCode.names e) p)
      simp only [relNum] at h
      simp [relNum,reduce_step,reflectCode,invert,i (SyntaxCode.names e) k (by omega)]

def Numbered (al : Listing (Z × Bool)) (t : ℕ → Probe J Z) :=
  Computable (fun n => relNum al Empty.elim (t n))

variable {al : Listing (Z × Bool)} {f g : ℕ → Probe J Z}

theorem num_and (h : Numbered al f) (k : Numbered al g) :
    Numbered al (fun n => .conj (f n) (g n)) := node_comp 2 h k
theorem num_or (h : Numbered al f) (k : Numbered al g) :
    Numbered al (fun n => .disj (f n) (g n)) := node_comp 3 h k
theorem num_neg {t : ℕ → Probe (up J) Z} (h : Numbered al t) :
    Numbered al (fun n => invert (t n)) :=
  ((reflect_rec al).to_comp.comp h).of_eq (fun n =>
    reflect_exact al (t n) _ _ (Nat.lt_succ_self _))

theorem num_nest (u : Addr) (h : Numbered al f) :
    Numbered al (fun n => nest false u (f n)) := by
  induction u generalizing f with
  | nil => exact h
  | cons d u ih =>
    exact ih (f := fun n => .box d (f n)) (node_comp 5 h (.const d.toNat))

theorem num_insist {t : ℕ → Bool → Probe J Z} (h : ∀ b, Numbered al (fun n => t n b)) :
    Numbered al (fun n => insist (t n)) := by
  have k : Numbered al (fun n => Mu.bind (sink J true) (invariantBody (t n false))) := by
    have y : Computable (fun n => relNum al (SyntaxCode.names Empty.elim) (liftVar some (t n false))) :=
      Computable.of_eq (h false) (fun n => (lift_code _ _ _ _ _ (fun v : Empty => v.elim)).symm)
    exact node_comp 6 (.const _) (node_comp 2 y (.const _))
  exact num_and (h true) (num_and (num_nest _ k) (num_nest _ k))

variable (J : Band) (al : Listing (Z × Bool)) (o : List (Bit A D)) (p : D → Claims) (i : Bool)

theorem clock_number (j : Bool) :
    Numbered al (fun n => inspectCheck (J := J) o p i (clockTest n) j) := by
  have sub (v : Bool) : Numbered al (fun n => inspectCheck (J := J) o p i (tick v n) false) := by
    let t := fun n => relNum al Empty.elim (inspectCheck (J := J) o p i (tick v n) false)
    let u := relNum al Empty.elim (inspectFlag (J := J) o p i false (fun w => w (some (v,some false))))
    let g := fun x => node 2 u (node 5 (node 5 x 0) 0)
    have r : Computable g := node_comp _ (.const u) (node_comp _ (node_comp _ .id (.const 0)) (.const 0))
    let f : ℕ → ℕ := Nat.rec (t 0) (fun _ k => g k)
    have step : Computable₂ (fun (_ : ℕ) (w : ℕ × ℕ) => g w.2) :=
      (r.comp (Computable.snd.comp .snd)).to₂
    have a : Computable f := Computable.nat_rec .id (.const _) step
    refine a.of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg g ih
  have row (v) : Numbered al (fun n => inspectCheck (J := J) o p i (clockRow v n) j) :=
    num_or (f := fun _ => inspectFlag o p i j (fun w => ¬ w (some (v,none)))) (Computable.const _)
      (num_nest (route j [false,false]) (num_nest [false,false] (num_nest [false,false] (sub v))))
  exact num_and (row false) (row true)

end SerialProof
end Index
