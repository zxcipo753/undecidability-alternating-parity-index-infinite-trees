module
public import Index.PositiveCompleteness
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 250000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

def Rising (d : FiniteTest Bool) :=
  let B := matrixTest (same listBool) d.bits
  ∀ q P, B.delta q false P → B.delta q true P

def OrderedCode (J : Band) (j : ℕ) :=
  ∃ d, readNumber listBool j = some d ∧ d.band = J ∧ Rising d

def increasingRows (r : Raw) := testAll r fun q => (subsets (keys r)).all fun l =>
  imp (rawStep r q (letterId listBool false) l.contains)
    (rawStep r q (letterId listBool true) l.contains)

theorem rows_rec : Primrec increasingRows := by
  change Primrec (fun r => increasingRows r)
  unfold increasingRows testAll keys imp rawStep
  program

theorem rows_spec (d : FiniteTest Bool) :
    increasingRows (rawOf listBool d) = true ↔ Rising d := by
  have step (q : Fin d.count) (a : Bool) (l : List Key) :
      rawStep (rawOf listBool d) q.val (letterId listBool a) l.contains = true ↔
        (matrixTest (same listBool) d.bits).delta q a (fun z => key z ∈ l) := by
    have h := (raw_exact listBool d).delta q a l.contains
    change rawStep _ _ _ _ = true ↔ (matrixTest _ _).delta _ _
      (fun z => l.contains (key z) = true) at h
    simpa only [List.contains_iff_mem] using h
  simp only [increasingRows,test_all,List.all_eq_true,imp_true,step]
  refine ⟨fun h q P => ?_,fun h q l _ => h q _⟩
  let f := fun k => decide (∃ z, key z = k ∧ P z)
  have g := h q _ (mem_subsets _ f)
  have e : (fun z : Atom d.band (Fin d.count) => key z ∈ (keys (rawOf listBool d)).filter f) = P := by
    funext z
    have k : key z ∈ keys (rawOf listBool d) := by
      rw [keys_eq]
      exact List.mem_map.mpr ⟨_,(atoms d.band d.count).all _,rfl⟩
    simp only [List.mem_filter,k,true_and,f,decide_eq_true_eq,key_inj.eq_iff,exists_eq_left]
  rwa [e] at g

def matchesPositive (J : Band) (n j : ℕ) :=
  matchBand J n j && increasingRows (tableData (alphabet listBool) j)

theorem positive_match_rec (J : Band) : Primrec₂ (matchesPositive J) :=
  (Primrec.and.comp ((match_rec J).comp .fst .snd) (rows_rec.comp ((table_rec _).comp .snd))).to₂

theorem positive_match (J : Band) (n j : ℕ) :
    matchesPositive J n j = true ↔ OrderedCode J j ∧ meaningOf listBool n = meaningOf listBool j := by
  rw [matchesPositive,Bool.and_eq_true,match_spec,parse_ok]
  unfold OrderedCode AtBand
  cases readNumber listBool j with
  | none => simp
  | some d =>
    simp only [Option.some.injEq]
    constructor
    · rintro ⟨⟨⟨_,rfl,u⟩,v⟩,w⟩
      exact ⟨⟨_,rfl,u,(rows_spec _).mp w⟩,v⟩
    · rintro ⟨⟨_,rfl,u,w⟩,v⟩
      exact ⟨⟨⟨_,rfl,u⟩,v⟩,(rows_spec _).mpr w⟩

theorem rising_flat {L : Tree Bool → Prop} (x : Presentation L)
    (h : ∀ q P, x.test.delta q false P → x.test.delta q true P) : Rising (flatten x) := by
  rintro q P ⟨b,v,e,w,c⟩
  obtain rfl := (same_iff _ _ _).mp e
  refine ⟨true,v,(same_iff _ _ _).mpr rfl,?_,c⟩
  exact (x.table.spec _ _ _).mpr (h _ _ ((x.table.spec _ _ _).mp w))

theorem positive_exists {n : ℕ} (h : PositiveLetter J (meaningOf listBool n)) :
    ∃ j, matchesPositive J n j = true := by
  obtain ⟨S,f,B,q,m,e⟩ := h
  let x : Presentation (meaningOf listBool n) :=
    ⟨J,S,⟨Finset.univ.toList,by simp,inferInstance⟩,B,
    ⟨fun i a w => decide (B.delta i a (fun z => w z = true)),fun _ _ _ => decide_eq_true_iff⟩,q,e⟩
  exact ⟨number listBool x,(positive_match _ _ _).mpr
    ⟨⟨_,read_number _ _,rfl,rising_flat x m⟩,(meaning_number _ _).symm⟩⟩

theorem synthesize_positive {f : ℕ → ℕ} (c : Computable f)
    (h : ∀ i, PositiveLetter J (meaningOf listBool (f i))) :
    ∃ g : ℕ → ℕ, Computable g ∧
      ∀ i, OrderedCode J (g i) ∧ meaningOf listBool (f i) = meaningOf listBool (g i) := by
  have q : ComputablePred (fun z : Duo => matchesPositive J (f z.1) z.2 = true) :=
    ComputablePred.computable_iff.mpr ⟨_,(positive_match_rec J).to_comp.comp (c.comp .fst) .snd,rfl⟩
  have ex := fun i => positive_exists (h i)
  exact ⟨_,Computable.find q ex,fun i => (positive_match _ _ _).mp (Nat.find_spec (ex i))⟩

theorem adjacent_gap (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ i,
      let L := meaningOf listBool (f i).1
      IncreasingCode J (f i).1 ∧ OrderedCode (larger J) (f i).2 ∧
      L = meaningOf listBool (f i).2 ∧ Minimum L J.width ∧
      (p i ↔ PositiveLetter J L) ∧ (p i ↔ PositiveMinimum L J.width) ∧
      (¬ p i ↔ PositiveMinimum L (J.width+1)) := by
  obtain ⟨a,g,h⟩ := positive_hard width p hp
  obtain ⟨b,k,e⟩ := synthesize_positive g (fun i => (h i).2.2.1)
  exact ⟨_,g.pair k,fun i => ⟨(h i).1,(e i).1,(e i).2,(h i).2.1,(h i).2.2.2⟩⟩

end Uniform
end Effective
end Index
