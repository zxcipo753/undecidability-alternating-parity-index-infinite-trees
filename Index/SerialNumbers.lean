module
public import Index.GeneralModal
public import Index.MixedFormula
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 1500000
variable {J K G : Band} {A V : Type}

variable {B : Type}

-- The unary fields distinguish the two relations independently of
-- whether the operator is a box or a diamond.
def relNum (al : Listing A) : {V : Type} → (V → ℕ) → Mu J Bool A V → ℕ
  | _,_,.atom f => node 0 (letterId (listBits al) f) 0
  | _,e,.var v => node 1 (e v) 0
  | _,e,.conj p q => node 2 (relNum al e p) (relNum al e q)
  | _,e,.disj p q => node 3 (relNum al e p) (relNum al e q)
  | _,e,.dia d p => node 4 (relNum al e p) d.toNat
  | _,e,.box d p => node 5 (relNum al e p) d.toNat
  | _,e,.bind c p => node 6 c.val (relNum al (names e) p)

variable (L : Alphabet A) (al : Listing (A × B)) (bl : Listing B) (R : B → B → Prop)

def expandDia (d : Bool) (x : ℕ) :=
  node 4 (node 4 (node 2 (localNumber bl (incoming L d)) x) 0) 0

def expandBox (d : Bool) (x : ℕ) :=
  node 5 (node 5 (node 3 (localNumber bl (incoming L d).neg) x) 0) 0

def eliminate : Action := fun t x y =>
  bif decide (t.1 = 0) then convertAtom al (fun g =>
    localNumber bl (selectTagTest L.fallback (fun z b => g (z.2,b)) 0 L.tags)) t.2.1
  else bif decide (t.1 = 1) then node 1 t.2.1 0
  else bif decide (t.1 = 2) then node 2 x y
  else bif decide (t.1 = 3) then node 3 x y
  else bif decide (t.1 = 4) then
    bif decide (t.2.2 = 0) then expandDia L bl false x else expandDia L bl true x
  else bif decide (t.1 = 5) then
    bif decide (t.2.2 = 0) then expandBox L bl false x else expandBox L bl true x
  else node 6 t.2.1 y

theorem eliminate_rec : Primrec (compute (eliminate L al bl)) := by
  apply compute_rec
  unfold RecursiveAction eliminate convertAtom
  unfold expandDia expandBox node
  routine

theorem eliminate_exact (p : Mu J Bool (A × B) V) (e : V → ℕ) (k : ℕ)
    (h : relNum al e p < k) :
    reduceCode (eliminate L al bl) k (relNum al e p) = (write bl R e (translate L p)).1 := by
  induction p generalizing k with
  | atom | var =>
    cases k
    · omega
    · simp [relNum,reduce_step,eliminate,translate,local_code,convert_exact,write,ref]
  | conj p q i j | disj p q i j =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 2 (relNum al e p) (relNum al e q)
      have v := node_size 3 (relNum al e p) (relNum al e q)
      simp only [relNum] at h
      simp [relNum,reduce_step,eliminate,translate,write,fork,i e k (by omega),j e k (by omega)]
  | dia d p i | box d p i =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 4 (relNum al e p) d.toNat
      have v := node_size 5 (relNum al e p) d.toNat
      simp only [relNum] at h
      have w := i e k (by omega)
      cases d <;> simp [relNum,reduce_step,eliminate,translate,write,unary,fork,
        expandDia,expandBox,w,local_code]
  | bind c p i =>
    cases k with
    | zero => omega
    | succ k =>
      have u := node_size 6 c.val (relNum al (names e) p)
      simp only [relNum] at h
      simp [relNum,reduce_step,eliminate,translate,write,capture,i (names e) k (by omega)]

noncomputable def serialOutput (J : Band) (n : ℕ) :=
  node 2 (localNumber bl (liveTest L.tags.length))
    (node 2 (number bl R (translate L (serialGuard J))) (compute (eliminate L al bl) n))

theorem serial_output_rec (J : Band) : Primrec (serialOutput L al bl R J) := by
  have n (k : ℕ) : Primrec (node 2 k) := by
    change Primrec (fun x => node 2 k x)
    unfold node
    routine
  exact (n _).comp ((n _).comp (eliminate_rec _ _ _))

theorem serial_output_exact (p : Mu J Bool (A × B) Empty) :
    serialOutput L al bl R J (relNum al Empty.elim p) =
      number bl R (unlabel L p) := by
  simp only [serialOutput,compute,eliminate_exact L al bl R p _ _ (Nat.lt_succ_self _),
    unlabel,number,write,fork,local_code]

theorem serial_compiler (J : Band) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ p : Mu J Bool (A × B) Empty, p.ranked Empty.elim →
      ∃ q : Mu J Unit B Empty,
        number bl R q = f (relNum al Empty.elim p) ∧ q.ranked Empty.elim ∧
        (p.positive (varyBit R) → q.positive R) ∧
        ∀ (X : Type) (M : Frame Unit B X) x,
          interp M q Empty.elim x ↔ (liveTest L.tags.length).holds M x ∧
            (serialBody (decodeFrame L M)).gfp x ∧ interp (decodeFrame L M) p Empty.elim x :=
  ⟨_,serial_output_rec L al bl R J,fun p n => ⟨_,(serial_output_exact _ _ _ _ p).symm,
    (unlabel_ranked _ _).mpr n,unlabel_positive _ _ _,fun _ M x => unlabel_exact L M x p⟩⟩

end SyntaxCode
end Index
