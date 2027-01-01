module
public import Index.TreeDecision
public import Index.GuardedGapNumbers
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 1500000
variable {J K G : Band} {A V : Type}

open Branching

def TreeLeast (n : ℕ) (b : Bool) (L : Tree Bool → Prop) :=
  (∃ K, K.width = n ∧ Definable K b L) ∧ ∀ K, K.width < n → ¬ Definable K b L

theorem least_at {L : Tree Bool → Prop} (r : Recognizes J L) (h : Minimum L J.width) :
    TreeLeast J.width false L :=
  ⟨⟨J,rfl,(ordinary_def _).mpr r⟩,fun I x v => h.2 I.width x (count_bound ((ordinary_def _).mp v))⟩

theorem positive_least_at {L : Tree Bool → Prop} (r : PositiveLetter J L) (h : PositiveMinimum L J.width) :
    TreeLeast J.width true L :=
  ⟨⟨J,rfl,(ordered_def _).mpr r⟩,fun I x v => h.2 I.width x (positive_count ((ordered_def _).mp v))⟩

theorem tree_pair (width : 3 ≤ J.width) (P : ℕ → Prop) (hp : REPred P) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i,
      ∃ (a : Directional (larger J)) (b : Directional (larger (up J))),
        treeNum a = (f i).1 ∧ treeNum b = (f i).2 ∧
        a.ranked Empty.elim ∧ b.ranked Empty.elim ∧ denotes a = denotes b ∧
        ¬ Definable (up J) false (denotes a) ∧
        (P i ↔ TreeLeast J.width false (denotes a)) ∧
        (¬ P i ↔ TreeLeast (J.width+1) false (denotes a)) := by
  obtain ⟨g,c,t⟩ := width_hard width P hp
  obtain ⟨l,cl,L⟩ := tree_output (larger J)
  obtain ⟨r,cr,R⟩ := tree_output (larger (up J))
  refine ⟨_,(cl.comp (Computable.fst.comp c)).pair (cr.comp (Computable.snd.comp c)),fun i => ?_⟩
  obtain ⟨a,ea,na,sa⟩ := L _ (t i).1.1
  obtain ⟨b,eb,nb,sb⟩ := R _ (t i).1.2.1
  have no := (t i).1.2.2.2.1
  have yes := (t i).2.1.trans (two_widths (t i).1.1 no).1
  have u : denotes a = meaningOf listBool (g i).1 := funext fun x => propext (sa x)
  have v : denotes b = meaningOf listBool (g i).2 := funext fun x => propext (sb x)
  have high : Recognizes (larger J) (meaningOf listBool (g i).1) :=
    (ordinary_def _).mp ⟨a,(tree_number _ _).mp na,by simp,u⟩
  refine ⟨a,b,ea,eb,(tree_number _ _).mp na,(tree_number _ _).mp nb,?_⟩
  rw [u,v,ordinary_def]
  refine ⟨(t i).1.2.2.1,no,⟨fun m => least_at (yes.mp m) ((t i).2.1.mp m),?_⟩,
    ⟨fun m => least_at high ((t i).2.2.mp m),fun h m =>
      h.2 J (Nat.lt_succ_self _) ((ordinary_def _).mpr (yes.mp m))⟩⟩
  rintro ⟨⟨I,k,d⟩,_⟩
  have z := count_bound ((ordinary_def _).mp d)
  rw [k] at z
  exact yes.mpr ((either_band z).resolve_right no)

theorem tree_pair_undecidable (width : 3 ≤ J.width) :
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧
      ∀ (a : Directional (larger J)) (b : Directional (larger (up J))),
        a.ranked Empty.elim → b.ranked Empty.elim → denotes a = denotes b →
        (TreeLeast J.width false (denotes a) ∨ TreeLeast (J.width+1) false (denotes a)) →
        (D (treeNum a,treeNum b) ↔ TreeLeast J.width false (denotes a)) := by
  rintro ⟨D,c,h⟩
  have hard : ∀ P : ℕ → Prop, REPred P → P ≤₀ D := by
    intro P hp
    obtain ⟨f,r,w⟩ := tree_pair width P hp
    refine ⟨f,r,fun i => ?_⟩
    obtain ⟨a,b,u,v,n,m,e,_,l,k⟩ := w i
    have g := h a b n m e ((em _).imp l.mp k.mp)
    rw [u,v] at g
    exact l.trans g.symm
  exact hard_undecidable hard c

theorem tree_positive_output (J : Band) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ i, OrderedCode J i →
      ∃ p : Directional J, treeNum p = f i ∧ p.ranked Empty.elim ∧
      p.positive (· ≤ ·) ∧ denotes p = meaningOf listBool i := by
  obtain ⟨b,r,e⟩ := compare_tree J
  let ok := fun i => matchesPositive J i i
  have v : Primrec ok := (positive_match_rec J).comp .id .id
  have c : Primrec₂ (fun i k => !ok i || (b (i,k) && check listBool (· ≤ ·) J true k)) :=
    (orP (notP (v.comp .fst)) (andP r ((check_rec _ _ _ _).comp .snd))).to₂
  have ord : ∀ i, ok i = true ↔ OrderedCode J i := by
    intro i
    exact (positive_match J i i).trans (and_iff_left rfl)
  have ex : ∀ i, ∃ k, (!ok i || (b (i,k) && check listBool (· ≤ ·) J true k)) = true := by
    intro i
    cases h : ok i with
    | false => exact ⟨0,rfl⟩
    | true =>
      obtain ⟨d,s,rfl,z⟩ := (ord i).mp h
      have p : PositiveLetter d.band (meaningOf listBool i) :=
        ⟨_,inferInstance,matrixTest (same listBool) d.bits,d.start,z,fun t => by simp [meaningOf,s]; rfl⟩
      obtain ⟨q,n,m,a⟩ := (ordered_def _).mpr p
      refine ⟨treeNum q,(Bool.and_eq_true _ _).mpr ⟨(e _ _).mpr ⟨q,rfl,n,?_⟩,
        (checked _ _ _ _ _).mpr ⟨q,rfl,n,m⟩⟩⟩
      exact fun t => Iff.of_eq (congrFun a t)
  obtain ⟨f,u,y⟩ := choose_number c ex
  refine ⟨f,u,fun i h => ?_⟩
  have t := y i
  rw [(ord i).mpr h] at t
  obtain ⟨l,z⟩ := (Bool.and_eq_true _ _).mp t
  obtain ⟨p,s,n,w⟩ := (e i _).mp l
  obtain ⟨q,g,_,o⟩ := (checked _ _ _ _ _).mp z
  obtain rfl := unique listBool (· ≤ ·) q p (g.trans s.symm)
  exact ⟨_,s,n,o rfl,funext fun x => propext (w x)⟩

theorem tree_gap (width : 3 ≤ J.width) (lt : J.width < G.width)
    (P : ℕ → Prop) (hp : REPred P) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i, ∃ (a : Directional J) (b : Directional G),
      treeNum a = (f i).1 ∧ treeNum b = (f i).2 ∧ a.ranked Empty.elim ∧
      b.ranked Empty.elim ∧ b.positive (· ≤ ·) ∧ denotes a = denotes b ∧
      UpwardBits (denotes a) ∧ TreeLeast J.width false (denotes a) ∧
      (P i ↔ Definable J true (denotes a)) ∧ (P i ↔ TreeLeast J.width true (denotes a)) ∧
      (¬ P i ↔ TreeLeast G.width true (denotes a)) := by
  obtain ⟨g,c,t⟩ := Cost.prescribed_gap width lt P hp
  obtain ⟨l,cl,L⟩ := tree_output J
  obtain ⟨r,cr,R⟩ := tree_positive_output G
  refine ⟨_,(cl.comp (Computable.fst.comp c)).pair (cr.comp (Computable.snd.comp c)),fun i => ?_⟩
  obtain ⟨v,o,e,m,y,s,u⟩ := t i
  obtain ⟨a,ea,na,sa⟩ := L _ v.1
  obtain ⟨b,eb,nb,hb,sb⟩ := R _ o
  have k := (tree_number _ _).mp na
  have h : denotes a = meaningOf listBool (g i).1 := funext fun x => propext (sa x)
  have low := (ordinary_def (J := J) _).mp ⟨a,k,by simp,h⟩
  have high := (ordered_def (J := G) _).mp ⟨b,nb,fun _ => hb,sb.trans e.symm⟩
  refine ⟨a,b,ea,eb,k,nb,hb,h.trans (e.trans sb.symm),?_⟩
  rw [h,ordered_def]
  refine ⟨v.2,least_at low m,y,⟨fun z => positive_least_at (y.mp z) (s.mp z),?_⟩,
    ⟨fun z => positive_least_at high (u.mp z),fun z a => z.2 J lt ((ordered_def _).mpr (y.mp a))⟩⟩
  rintro ⟨⟨I,k',d⟩,_⟩
  by_contra bad
  exact (u.mp bad).2 I.width (k'.symm ▸ lt) (positive_count ((ordered_def _).mp d))

def IncreasingTree (J : Band) (i : ℕ) :=
  ∃ p : Directional J, treeNum p = i ∧ p.ranked Empty.elim ∧ UpwardBits (denotes p)

def PositiveTree (J : Band) (i : ℕ) :=
  ∃ p : Directional J, treeNum p = i ∧ p.ranked Empty.elim ∧
    UpwardBits (denotes p) ∧ Definable J true (denotes p)

theorem marked_number (p : Directional J) :
    markedOut J (treeNum p) = treeNum (Branching.marked (toTree p)) := by
  rw [treeNum,treeNum,Branching.marked,protect_code,markedOut,compute_exact,number,marked_code]

theorem positive_tree_re (J : Band) : REPred (PositiveTree J) := by
  have m : Primrec (markedOut J) := (protect_rec _ _ _ _).comp (translation_rec _ _ _)
  apply search_re (f := fun k i => treeOK J k && check listBool (· ≤ ·) J true i &&
      equivalentN listBool false true J J i (markedOut J k))
    (andP (andP ((check_rec _ _ _ _).comp .fst) ((check_rec _ _ _ _).comp .snd))
      ((equivalent_rec _ _ _ _ _).comp .snd (m.comp .fst))).to₂
  intro k
  simp only [treeOK,Bool.and_eq_true,valid_spec,checked]
  constructor
  · rintro ⟨_,⟨⟨p,rfl,np⟩,q,rfl,nq,o⟩,w⟩
    have n := (tree_number _ _).mpr np
    rw [show markedOut J _ = _ from marked_number p] at w
    have z := (marked_index false n (H := denotes p) (fun _ => Iff.rfl)).mp
      ⟨q,nq,o trivial,(equivalent_spec _ _ _ _ _ nq (marked_rank n)).mp w⟩
    exact ⟨p,rfl,np,positive_increases z,(ordered_def _).mpr z⟩
  · rintro ⟨p,rfl,np,_,d⟩
    have n := (tree_number _ _).mpr np
    obtain ⟨q,nq,o,w⟩ := (marked_index false n (H := denotes p)
      (fun _ => Iff.rfl)).mpr ((ordered_def _).mp d)
    refine ⟨_,⟨⟨p,rfl,np⟩,q,rfl,nq,fun _ => o⟩,?_⟩
    rw [show markedOut J _ = _ from marked_number p]
    exact (equivalent_spec _ _ _ _ _ nq (marked_rank n)).mpr w

theorem positive_tree_complete (width : 3 ≤ J.width) :
    Complete (PositiveTree J) ∧ ¬ ∃ D : ℕ → Prop, ComputablePred D ∧
      ∀ i, IncreasingTree J i → (D i ↔ PositiveTree J i) := by
  have red : ∀ p : ℕ → Prop, REPred p → ∃ f : ℕ → ℕ, Computable f ∧ ∀ i,
      IncreasingTree J (f i) ∧ (p i ↔ PositiveTree J (f i)) := by
    intro p hp
    obtain ⟨f,c,t⟩ := tree_gap width (G := larger J) (Nat.lt_succ_self _) p hp
    refine ⟨_,Computable.fst.comp c,fun i => ?_⟩
    obtain ⟨a,_,e,_,n,_,_,_,inc,_,y,_⟩ := t i
    refine ⟨⟨a,e,n,inc⟩,fun h => ⟨a,e,n,inc,y.mp h⟩,?_⟩
    rintro ⟨q,u,_,_,d⟩
    obtain rfl := unique listBool (· ≤ ·) q a (u.trans e.symm)
    exact y.mpr d
  have hard : ∀ p : ℕ → Prop, REPred p → p ≤₀ PositiveTree J := by
    intro p hp
    obtain ⟨f,r,h⟩ := red p hp
    exact ⟨f,r,fun i => (h i).2⟩
  exact ⟨⟨positive_tree_re _,hard,hard_undecidable hard⟩,no_promised_decider red⟩

end SyntaxCode
end Index
