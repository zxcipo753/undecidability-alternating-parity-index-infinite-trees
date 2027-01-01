module
public import Index.FrameDecision
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

variable {B : Type}

def convertAtom (al : Listing A) (f : (A → Bool) → ℕ) (i : ℕ) :=
  ((listBits al).states.map f)[i]?.getD 0

theorem convert_exact (al : Listing A) (f : (A → Bool) → ℕ) (p : A → Bool) :
    convertAtom al f (letterId (listBits al) p) = f p := by
  simp only [convertAtom,letterId,List.getElem?_map,List.getElem?_eq_getElem
    (stateNumber (listBits al) p).isLt]
  exact congrArg f (state_number _ p)

def substitution (al : Listing A) (bl : Listing B) (f : B → A) : Algebra :=
  ⟨convertAtom al (fun g => node 0 (letterId (listBits bl) (g ∘ f)) 0),
   fun i => node 1 i 0,node 2,node 3,fun x => node 4 x 0,fun x => node 5 x 0,node 6⟩

theorem substitute_rec (al : Listing A) (bl : Listing B) (f : B → A) :
    Primrec (compute (action (substitution al bl f))) := by
  apply compute_rec
  unfold RecursiveAction action substitution convertAtom
  dsimp only
  unfold node
  routine

theorem substitute_exact (al : Listing A) (bl : Listing B) (f : B → A) (S : B → B → Prop)
    (p : Mu J Unit A V) (e : V → ℕ) :
    fold al (substitution al bl f) e p = (write bl S e (mapAtoms f p)).1 := by
  induction p <;> simp_all [fold,write,mapAtoms,substitution,convert_exact,literal,
    leaf,ref,fork,unary,capture]

abbrev pairBits := listPair listBool listBool
def liftCode (f : Bool × Bool → Bool) := compute (action (substitution listBool pairBits f))

theorem lift_exact (f : Bool × Bool → Bool) (p : Mu J Unit Bool Empty) :
    liftCode f (number listBool (· ≤ ·) p) = number pairBits Eq (mapAtoms f p) := by
  rw [liftCode,compute_exact,substitute_exact _ _ _ Eq]
  rfl

noncomputable def promise (binary : Bool) (J : Band) (k : ℕ) :=
  valid listBool (· ≤ ·) J k &&
    impliesN pairBits (false,false) binary J J (liftCode firstBit k) (liftCode joinedBit k)

theorem promise_rec (binary : Bool) (J : Band) : Primrec (promise binary J) :=
  andP (check_rec _ _ _ _) ((implies_rec _ _ _ _ _).comp (substitute_rec _ _ _) (substitute_rec _ _ _))

theorem promise_exact (binary fin : Bool) (J : Band) (k : ℕ) :
    promise binary J k = true ↔ ∃ p : Mu J Unit Bool Empty,
      number listBool (· ≤ ·) p = k ∧ p.ranked Empty.elim ∧ FrameIncreasing binary fin p := by
  have step (p : Mu J Unit Bool Empty) (n : p.ranked Empty.elim) :
      impliesN pairBits (false,false) binary J J
        (liftCode firstBit (number listBool (· ≤ ·) p))
        (liftCode joinedBit (number listBool (· ≤ ·) p)) = true ↔ FrameIncreasing binary fin p := by
    rw [lift_exact,lift_exact,implies_spec _ _ Eq binary fin ((map_rank _ _ _).mpr n)
      ((map_rank _ _ _).mpr n),monotone_substitution]
  rw [promise,Bool.and_eq_true,valid_spec]
  constructor
  · rintro ⟨⟨p,rfl,h⟩,v⟩
    exact ⟨p,rfl,h,(step p h).mp v⟩
  · rintro ⟨p,rfl,h,v⟩
    exact ⟨⟨p,rfl,h⟩,(step p h).mpr v⟩

def MonotoneInput (binary fin : Bool) (J : Band) (k : ℕ) :=
  ∃ p : Mu J Unit Bool Empty,
    number listBool (· ≤ ·) p = k ∧ p.ranked Empty.elim ∧ FrameIncreasing binary fin p

theorem monotonicity_decidable (binary fin : Bool) (J : Band) :
    ComputablePred (MonotoneInput binary fin J) :=
  ComputablePred.computable_iff.mpr ⟨_,(promise_rec binary J).to_comp,
    funext fun k => propext (promise_exact binary fin J k).symm⟩

def PositiveProblem (binary fin : Bool) (J : Band) (k : ℕ) :=
  MonotoneInput binary fin J k ∧ Problem listBool (· ≤ ·) binary fin J J true k

theorem positive_problem_re (binary fin : Bool) (J : Band) :
    REPred (PositiveProblem binary fin J) := by
  apply search_re (f := fun k i => promise binary J k && check listBool (· ≤ ·) J true i &&
      equivalentN listBool false binary J J i k)
    (andP (andP ((promise_rec binary J).comp .fst) ((check_rec _ _ _ _).comp .snd))
      ((equivalent_rec _ _ _ _ _).comp .snd .fst)).to₂
  intro k
  simp only [Bool.and_eq_true,promise_exact binary fin,checked]
  constructor
  · rintro ⟨_,⟨⟨p,rfl,np,m⟩,q,rfl,nq,w⟩,e⟩
    exact ⟨⟨p,rfl,np,m⟩,p,rfl,np,q,nq,fun _ => w trivial,(equivalent_spec _ _ _ binary fin nq np).mp e⟩
  · rintro ⟨⟨p,rfl,np,m⟩,h⟩
    obtain ⟨q,nq,w,e⟩ := (membership _ _ _ _ _ _ p np).mp h
    exact ⟨_,⟨⟨p,rfl,np,m⟩,q,rfl,nq,fun _ => w rfl⟩,(equivalent_spec _ _ _ binary fin nq np).mpr e⟩

end SyntaxCode
end Index
