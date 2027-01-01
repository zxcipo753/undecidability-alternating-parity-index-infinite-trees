module
public import Index.Breakpoint
@[expose] public section
namespace Index
open scoped Classical

variable {J : Band} {Q : Type} {L : Tree Bool → Prop} {l h : Color J}

def guessBelow (D : NPTA J Bool Q) : NPTA J Bool Q :=
  fun x a k f => ∃ b, (b = true → a = true) ∧ D x b k f

theorem guess_below (D : NPTA J Bool Q) (q : Q) (t : Tree Bool) :
    NRun (guessBelow D) q t ↔ ∃ s, (∀ u, s u = true → t u = true) ∧ NRun D q s := by
  constructor
  · rintro ⟨s,c,z,r,p⟩
    unfold guessBelow at r
    choose b e w using r
    exact ⟨b,e,s,c,z,w,p⟩
  · rintro ⟨b,e,s,c,z,w,p⟩
    exact ⟨s,c,z,fun u => ⟨b u,e u,w u⟩,p⟩

theorem nd_positive [Fintype Q] (D : NPTA J Bool Q) (q : Q) (inc : UpwardBits L)
    (eq : ∀ t, NRun D q t ↔ L t) : PositiveLetter J L := by
  refine ⟨_,inferInstance,nondetTest (guessBelow D),q,?_,fun t => ?_⟩
  · rintro _ _ ⟨c,f,⟨b,_,r⟩,v⟩
    exact ⟨c,f,⟨b,fun _ => rfl,r⟩,v⟩
  · rw [nondet_run,guess_below]
    exact ⟨fun ⟨s,e,w⟩ => inc s t e ((eq s).mp w),
      fun w => ⟨t,fun _ => id,(eq t).mpr w⟩⟩

def PositiveOn (J : Band) (l h : Color J) (L : Tree Bool → Prop) :=
  ∃ (S : Type) (_ : Fintype S) (B : Test J Bool S) (q : S), Supports B [l,h] ∧
    (∀ r P, B.delta r false P → B.delta r true P) ∧ ∀ t, Accept B q t ↔ L t

theorem positive_round [Fintype Q] {B : Test J Bool Q} {q : Q}
    (cols : RoundColors l h) (supp : Supports B [l,h]) (inc : UpwardBits L)
    (eq : ∀ t, Accept B q t ↔ L t) : PositiveOn J l h L := by
  let D := guessBelow (breakpoint B l h)
  refine ⟨Debt Q,inferInstance,nondetTest D,freshDebt q,?_,?_,fun t => ?_⟩
  · rintro x a P S m ⟨k,f,⟨b,r,e,v⟩,z⟩
    refine ⟨k,f,⟨b,r,e,v⟩,fun i => m _ ?_ (z i)⟩
    change k ∈ [l,h]
    rw [e]
    split <;> simp
  · rintro _ _ ⟨c,f,⟨b,_,r⟩,v⟩
    exact ⟨c,f,⟨b,fun _ => rfl,r⟩,v⟩
  · rw [nondet_run,guess_below]
    have exactD := fun s => (breakpoint_exact cols supp q s).trans (eq s)
    exact ⟨fun ⟨s,e,w⟩ => inc s t e ((exactD s).mp w),
      fun w => ⟨t,fun _ => id,(exactD t).mpr w⟩⟩

def reverseBits (L : Tree Bool → Prop) (t : Tree Bool) := ¬ L (fun u => !(t u))

theorem reverse_increases (inc : UpwardBits L) : UpwardBits (reverseBits L) := by
  intro s t st w v
  apply w
  apply inc _ _ _ v
  intro u r
  cases e : s u
  · rfl
  · simp [st u e] at r

def reverseTest (B : Test J Bool Q) := pull (dualTest B) Bool.not

theorem reverse_exact (B : Test J Bool Q) (q : Q) (t : Tree Bool) :
    Accept (reverseTest B) q t ↔ ¬ Accept B q (fun u => !(t u)) := by
  let s := fun u => !(t u)
  change Accept (dualTest B) q s ↔ ¬ Accept B q s
  exact ⟨fun w v => excludes w (dual_move v),
    fun n => dual_move ((determined (run_bound B s) ([],q)).resolve_left n)⟩

theorem reverse_support {B : Test J Bool Q} (supp : Supports B [l,h]) :
    Supports (reverseTest B) [l,h] := by
  intro q a P S m v w
  exact v (supp _ _ _ _ (fun z r n u => n (m z r u)) w)

theorem undo_reverse (a : PositiveOn (up J) l h (reverseBits L)) : PositiveOn J l h L := by
  obtain ⟨S,f,B,q,s,p,e⟩ := a
  let C := reverseTest B
  let tr : Color (up (up J)) → Color J := id
  have ren : Renames (J := up (up J)) (K := J) [l,h] tr := by
    constructor
    · intro i _
      change EvenP (J.lo + i.val) = EvenP (J.lo + 1 + 1 + i.val)
      unfold EvenP
      congr 1
      exact propext (by omega)
    · intro i _ j _ z
      change J.lo + i.val ≤ J.lo + j.val
      change J.lo + 1 + 1 + i.val ≤ J.lo + 1 + 1 + j.val at z
      omega
  have support : Supports C [l,h] := reverse_support s
  refine ⟨S,f,widen C tr,q,?_,?_,fun t => ?_⟩
  · exact fun _ _ _ _ m => support _ _ _ _ (fun z v => m _ v)
  · exact fun r _ n w => n (p r _ w)
  · rw [rename_index support ren,reverse_exact,e]
    simp [reverseBits]

theorem small_positive [Fintype Q] {B : Test J Bool Q} {q : Q}
    (cols : l = h ∨ color J h = color J l + 1) (supp : Supports B [l,h])
    (inc : UpwardBits L) (eq : ∀ t, Accept B q t ↔ L t) : PositiveOn J l h L := by
  have sign : ∀ (K : Band) (i j : Color K),
      i = j ∨ color K j = color K i + 1 → EvenP (color K j) = true → RoundColors i j := by
    intro K i j a z
    refine ⟨z,a.imp_right (fun e => ⟨by omega,?_⟩)⟩
    rw [e,parity_succ] at z
    simpa using z
  by_cases z : EvenP (color J h) = true
  · exact positive_round (sign _ _ _ cols z) supp inc eq
  have shift : ∀ i : Color J, color (up J) i = color J i+1 := by
    intro i; simp [color,up,Nat.add_right_comm]
  have ok : RoundColors (J := up J) l h := by
    apply sign
    · rw [shift,shift]
      exact cols.imp_right (by omega)
    · rw [shift,parity_succ]
      simpa using z
  apply undo_reverse
  apply positive_round (q := q) ok (reverse_support supp) (reverse_increases inc)
  intro t
  rw [reverse_exact,eq]
  rfl

theorem width_two_positive (w : J.width = 2) (inc : UpwardBits L) (r : Recognizes J L) :
    PositiveLetter J L := by
  obtain ⟨Q,f,B,q,e⟩ := r
  let h : Color J := ⟨1,by omega⟩
  have supp : Supports B [base J,h] := by
    intro x a P S m
    apply B.mono
    intro z
    apply m
    have b := z.2.2.isLt
    simp only [List.mem_cons,List.not_mem_nil,or_false,Fin.ext_iff,base,h]
    omega
  obtain ⟨S,g,C,i,_,p,v⟩ := small_positive (Or.inr rfl) supp inc e
  exact ⟨S,g,C,i,p,v⟩

-- In the two-slot representation of [k,k], transitions are independent
-- of the second slot, including on unreachable states.
def singleBand (k : ℕ) : Band := ⟨k,2,le_rfl⟩

def SingleLanguage (k : ℕ) (L : Tree Bool → Prop) :=
  ∃ (S : Type) (_ : Fintype S) (B : Test (singleBand k) Bool S) (q : S),
    Supports B [base (singleBand k)] ∧ ∀ t, Accept B q t ↔ L t

theorem width_one_positive (k : ℕ) (inc : UpwardBits L) (r : SingleLanguage k L) :
    ∃ (S : Type) (_ : Fintype S) (B : Test (singleBand k) Bool S) (q : S),
      Supports B [base (singleBand k)] ∧ (∀ x P, B.delta x false P → B.delta x true P) ∧
      ∀ t, Accept B q t ↔ L t := by
  obtain ⟨Q,f,B,q,s,e⟩ := r
  have supp : Supports B [base (singleBand k),base (singleBand k)] :=
    fun _ _ _ _ m => s _ _ _ _ (fun z v => m z (List.mem_cons_of_mem _ v))
  obtain ⟨S,g,C,i,c,p,v⟩ := small_positive (Or.inl rfl) supp inc e
  exact ⟨S,g,C,i,fun _ _ _ _ m => c _ _ _ _ (fun z a => m _ (by simpa using a)),p,v⟩

end Index
