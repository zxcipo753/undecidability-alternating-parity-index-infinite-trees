module
public import Index.ModelNumbers
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

variable (al : Listing A) (a : A) (R : A → A → Prop)

def impliesN (binary : Bool) (J K : Band) (p q : ℕ) :=
  (List.range (ceilingSize (compute (action cost) p) (compute (action cost) q) + 1)).all
    fun r => checksAt al a binary J.lo K.lo p q (witnessSize r (unionBand J (up K)).width)

theorem implies_rec (binary : Bool) (J K : Band) : Primrec₂ (impliesN al a binary J K) := by
  unfold Primrec₂ impliesN
  apply allP (rangeP (addP (ceiling_rec.comp (cost_rec.comp .fst) (cost_rec.comp .snd)) (.const 1)))
  exact (checks_rec al a binary J.lo K.lo).comp
    ((fstP .fst).pair ((sndP .fst).pair (witness_rec.comp .snd (.const _))))

theorem implies_spec (binary fin : Bool) {p : Mu J Unit A Empty} {q : Mu K Unit A Empty}
    (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim) :
    impliesN al a binary J K (number al R p) (number al R q) = true ↔ FrameImplies binary fin p q := by
  simp only [impliesN,compute_exact,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,checks_exact]
  constructor
  · intro h
    by_contra no
    obtain ⟨r,b,M,x,d,u,v⟩ := small_failure binary fin al p q np nq no
    exact v (h r b M d x u)
  · exact fun h _ _ M d => h _ M ⟨d,fun _ => inferInstance⟩

def equivalentN (binary : Bool) (J K : Band) (p q : ℕ) :=
  impliesN al a binary J K p q && impliesN al a binary K J q p

theorem equivalent_rec (binary : Bool) (J K : Band) :
    Primrec₂ (equivalentN al a binary J K) :=
  (andP ((implies_rec al a binary J K).comp .fst .snd)
    ((implies_rec al a binary K J).comp .snd .fst)).to₂

theorem equivalent_spec (binary fin : Bool) {p : Mu J Unit A Empty} {q : Mu K Unit A Empty}
    (np : p.ranked Empty.elim) (nq : q.ranked Empty.elim) :
    equivalentN al a binary J K (number al R p) (number al R q) = true ↔
      FrameEquivalent binary fin p q := by
  rw [equivalentN,Bool.and_eq_true,implies_spec al a R binary fin np nq,
    implies_spec al a R binary fin nq np]
  exact ⟨fun h Y M c x => ⟨h.1 Y M c x,h.2 Y M c x⟩,
    fun h => ⟨fun Y M c x => (h Y M c x).mp,fun Y M c x => (h Y M c x).mpr⟩⟩

noncomputable def valid (J : Band) := check al R J false

theorem valid_spec (J : Band) (k : ℕ) :
    valid al R J k = true ↔ ∃ p : Mu J Unit A Empty, number al R p = k ∧ p.ranked Empty.elim := by
  simp [valid,checked]

def Expressible (binary fin : Bool) (K : Band) (positiveOnly : Bool)
    (p : Mu J Unit A Empty) :=
  ∃ q : Mu K Unit A Empty, q.ranked Empty.elim ∧ (positiveOnly = true → q.positive R) ∧
    FrameEquivalent binary fin q p

def Problem (binary fin : Bool) (J K : Band) (positiveOnly : Bool) (k : ℕ) :=
  ∃ p : Mu J Unit A Empty, number al R p = k ∧ p.ranked Empty.elim ∧
    Expressible R binary fin K positiveOnly p

theorem membership (binary fin : Bool) (K : Band) (b : Bool) (p : Mu J Unit A Empty)
    (h : p.ranked Empty.elim) :
    Problem al R binary fin J K b (number al R p) ↔ Expressible R binary fin K b p := by
  constructor
  · rintro ⟨q,t,_,u⟩
    exact unique al R q p t ▸ u
  · exact fun u => ⟨p,rfl,h,u⟩

include a in
theorem problem_re (binary fin : Bool) (J K : Band) (b : Bool) :
    REPred (Problem al R binary fin J K b) := by
  apply search_re (f := fun k i => valid al R J k && check al R K b i &&
      equivalentN al a binary K J i k)
    (andP (andP ((check_rec al R J false).comp .fst) ((check_rec al R K b).comp .snd))
      ((equivalent_rec al a binary K J).comp .snd .fst)).to₂
  intro k
  simp only [Bool.and_eq_true,valid_spec,checked]
  constructor
  · rintro ⟨_,⟨⟨p,rfl,np⟩,q,rfl,nq,w⟩,e⟩
    exact ⟨p,rfl,np,q,nq,w,(equivalent_spec al a R binary fin nq np).mp e⟩
  · rintro ⟨p,rfl,np,q,nq,w,e⟩
    exact ⟨_,⟨⟨p,rfl,np⟩,q,rfl,nq,w⟩,(equivalent_spec al a R binary fin nq np).mpr e⟩

end SyntaxCode
end Index
