module
public import Index.UnaryCollapse
@[expose] public section
namespace Index
namespace LinearFrame
open scoped Classical
open PrefixTopology SerialProof
set_option maxHeartbeats 1200000
variable {J : Band} {A Q X V : Type}

open SyntaxCode

def height : {V : Type} → Mu J Unit A V → ℕ
  | _,.atom _ | _,.var _ => 0
  | _,.conj p q | _,.disj p q => max (height p) (height q)
  | _,.dia _ p | _,.box _ p => height p
  | _,.bind _ p => height p + 1

theorem height_blocks (p : Mu J Unit A V) (d : Depths V) (n k : ℕ)
    (h : ∀ v, (d v).2 ≤ k) (l : k + height p ≤ n) : Blocks n d p := by
  induction p generalizing k with
  | atom | var => trivial
  | dia _ _ i | box _ _ i => exact i _ _ h l
  | conj _ _ i j | disj _ _ i j =>
    rw [height] at l
    exact ⟨i _ k h (by omega),j _ k h (by omega)⟩
  | bind c p i =>
    rw [height] at l
    let b := EvenP (color J c)
    have y : ∀ j, endsHere d b p j → j ≤ k+1 := by
      rintro _ (rfl|⟨v,_,rfl⟩)
      · omega
      have m := h v
      unfold extendDepth
      split <;> omega
    obtain ⟨j,r,z⟩ := largest_depth (P := endsHere d b p) (.inl rfl) _ y
    have u := y j r
    refine ⟨j,r,z,by omega,i _ (k+1) ?_ (by omega)⟩
    rintro (_|v)
    · exact u
    · exact (h v).trans (Nat.le_succ _)

theorem positive_collapse [Fintype A] [Nonempty A] (p : Mu J Unit A Empty) (R : A → A → Prop)
    (rf : ∀ x, R x x) (tr : ∀ x y z, R x y → R y z → R x z)
    (h : MonoAt true p R) : FitsBand p R buchiBand ∧ FitsBand p R coBand := by
  let K : Band := ⟨0,height p + 2,by omega⟩
  have k := height_blocks p Empty.elim (height p) 0 (fun v => v.elim) (by omega)
  obtain ⟨q,n,_,_,e,_⟩ := reassign (K := K) p _ k (by simp [K]) Empty.elim (fun v => v.elim)
  have m : MonoAt true q R := by
    intro Y M N u v w i x
    rw [e Y M,e Y N]
    exact h Y M N u v w i x
  let a : Symbol A := (Classical.arbitrary _,fun _ => false)
  have transfer (L : Band) (g : FitsBand q R L) : FitsBand p R L := by
    obtain ⟨z,r,w,y⟩ := g
    refine ⟨z,r,w,fun Y M u x => ?_⟩
    rw [← e Y M]
    exact y Y M u x
  exact (both_ranked a n rf tr (monotone_all n m)).imp (transfer _) (transfer _)

theorem degree_one [Fintype A] (p : Mu J Unit A Empty) :
    FitsBand p Eq buchiBand ∧ FitsBand p Eq coBand := by
  by_cases a : Nonempty A
  · apply positive_collapse p Eq (fun _ => rfl) (fun _ _ _ => Eq.trans)
    intro Y M N _ _ h w x
    have e : M = N := by
      cases M
      cases N
      cases funext w
      cases h
      rfl
    rw [e]
    exact id
  have k (K : Band) : FitsBand p Eq K :=
    ⟨.atom (fun _ => false),trivial,fun _ _ _ => id,fun _ M _ x => (a ⟨M.label x⟩).elim⟩
  exact ⟨k _,k _⟩

theorem one_positive (p : Mu J Unit Bool Empty) (h : MonoAt true p (· ≤ ·)) :
    FitsBand p (· ≤ ·) buchiBand ∧ FitsBand p (· ≤ ·) coBand :=
  positive_collapse p _ (fun _ => le_rfl) (fun _ _ _ => le_trans) h

end LinearFrame
end Index
