module
public import Index.SerialWatch
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Mark
set_option maxHeartbeats 1000000
variable {J : Band} {X A Q D : Type} {e : Edges X}

def graphFlags (B : SideTests X A D) (Y : Bool → (X → A) → Prop)
    (s : SignalsAt X A D) : Flags where
  C := readPair B s
  H i := readBase B s ∧ readPair B s ∧ differentAt B s (!i)
  R i := readBase B s ∧ ∃ y, (∀ z, s z (.inl (y z))) ∧ Y i y

theorem unique_base {s : SignalsAt X A D} {x : X → A}
    (n : exclusiveBits s) (a : ∀ z, s z (.inl (x z))) (K : (X → A) → Prop) :
    (∃ y, (∀ z, s z (.inl (y z))) ∧ K y) ↔ K x := by
  constructor
  · rintro ⟨y,l,h⟩
    exact (show y = x from funext (fun z => n.1 z _ _ (l z) (a z))) ▸ h
  · exact fun h => ⟨x,a,h⟩

theorem projected (B : SideTests X A D) {V : Bool → (X → A) → Prop}
    (sound : ∀ i w, B.correct i w → V i (B.letter i ∘ w))
    {s : SignalsAt X A D} {x : X → A} {i : Bool}
    (a : ∀ z, s z (.inl (x z))) (c : readPair B s) (r : ¬ differentAt B s i) :
    V i x := by
  obtain ⟨w,f,h⟩ := c i
  have eq : x = B.letter i ∘ w :=
    funext (fun z => Classical.byContradiction (fun h => r ⟨z,_,_,a z,f z,h⟩))
  rw [eq]
  exact sound i w h

theorem graph_exceptions (B : SideTests X A D) (s : SignalsAt X A D) :
    (graphDecode B s ≠ .bottom ↔ ¬ exclusiveBits s ∨ readBase B s ∨ readPair B s) ∧
    (graphDecode B s = .top ↔ ¬ exclusiveBits s ∨
      (readBase B s ∧ readPair B s ∧ differentAt B s false ∧ differentAt B s true)) := by
  unfold graphDecode
  split_ifs <;> simp_all

theorem graph_table (B : SideTests X A D) {V Y : Bool → (X → A) → Prop}
    (cover : Covers B.base V Y) (sound : ∀ i w, B.correct i w → V i (B.letter i ∘ w))
    (s : SignalsAt X A D) (m : Mark) (e : graphDecode B s = .letter m) :
    Table m (graphFlags B Y s) := by
  by_cases n : exclusiveBits s
  swap
  · simp [graphDecode,n] at e
  by_cases d : readBase B s
  · obtain ⟨x,a,u⟩ := d
    have h : readBase B s := ⟨x,a,u⟩
    have b := fun i => unique_base n a (Y i)
    by_cases l : readPair B s
    · have certain : ∀ i, ¬ differentAt B s i → Y i x ∧ ¬ Y (!i) x :=
        fun i r => cover.2 i x (projected B sound a l r)
      by_cases p : differentAt B s true
      · by_cases q : differentAt B s false
        · simp [graphDecode,n,h,l,p,q] at e
        · have t := certain false q
          simp [graphDecode,n,h,l,p,q] at e
          subst m
          simp [Table,graphFlags,h,l,p,q,b,t.1]; exact t.2
      · have q : differentAt B s false := by
          by_contra bad
          exact (certain false bad).2 (certain true p).1
        have t := certain true p
        simp [graphDecode,n,h,l,p] at e
        subst m
        simp [Table,graphFlags,h,l,p,q,b,t.1]; exact t.2
    · simp [graphDecode,n,h,l] at e
      subst m
      obtain ⟨i,y⟩ := (cover.1 _).mp u
      exact ⟨iff_of_false l (by simp),fun _ => iff_of_false (fun t => l t.2.1) (by simp),
        i,h,(b i).mpr y⟩
  · by_cases l : readPair B s
    · simp [graphDecode,n,d,l] at e
      subst m
      simp [Table,graphFlags,d,l]
    · simp [graphDecode,n,d,l] at e


end SerialProof
end Index
