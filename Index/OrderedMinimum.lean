module
public import Index.FrameChains
public import Index.OrderedPresentation
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open SyntaxCode

def Admits (K : Band) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ q : Mu K Unit Bool Empty, q.ranked Empty.elim ∧
    (b = true → q.positive (· ≤ ·)) ∧ FrameEquivalent false fin q p

def Least (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  (∃ I, I.width = n ∧ Admits I b fin p) ∧ ∀ I, I.width < n → ¬ Admits I b fin p

def Chain (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  ∃ (I : Band) (q : Mu I Unit Bool Empty), Blocks n Empty.elim q ∧
    (b = true → q.positive (· ≤ ·)) ∧ FrameEquivalent false fin q p

def ChainLeast (n : ℕ) (b fin : Bool) (p : Mu J Unit Bool Empty) :=
  Chain n b fin p ∧ ∀ m < n, ¬ Chain m b fin p

theorem minimum {b fin : Bool} {p : Mu J Unit Bool Empty} (h : Admits K b fin p)
    (bad : ¬ Admits (up K) b fin p) :
    Least K.width b fin p ∧ ChainLeast K.width b fin p := by
  have lower : ∀ m < K.width, ¬ Chain m b fin p := by
    rintro m l ⟨I,x,t,k,u⟩
    obtain ⟨a,d,f,g⟩ := frame_blocks (K := up K) l x t
    exact bad ⟨a,d,fun z => (f _).mpr (k z),
      fun _ M i z => (g _ _ _ M i z).trans (u _ M i z)⟩
  have chain (I) (a : Admits I b fin p) : Chain I.width b fin p := by
    obtain ⟨q,r,y,e⟩ := a
    exact ⟨_,q,ranked_blocks _ _ r Empty.elim (fun v => v.elim),y,e⟩
  exact ⟨⟨⟨K,rfl,h⟩,fun I k a => lower _ k (chain I a)⟩,chain _ h,lower⟩

def Bounds (G : Band) (P : Prop) (p : Mu J Unit Bool Empty) :=
  ∀ fin, FrameIncreasing false fin p ∧ Least J.width false fin p ∧
    ChainLeast J.width false fin p ∧
    (P → ChainLeast J.width true fin p) ∧ (¬ P → ChainLeast G.width true fin p) ∧
    Admits G true fin p ∧ (P ↔ Admits J true fin p) ∧
    (P ↔ Least J.width true fin p) ∧ (¬ P ↔ Least G.width true fin p)

theorem bounds {P : Prop} {p : Mu J Unit Bool Empty} (lt : J.width < G.width)
    (n : p.ranked Empty.elim) (h : ∀ fin, Admits G true fin p)
    (y : P → ∀ fin, Admits J true fin p)
    (lo : ∀ fin, ¬ Admits (up J) false fin p)
    (hi : ¬ P → ∀ fin, ¬ Admits (up G) true fin p) : Bounds G P p := by
  intro fin
  have raw : Admits J false fin p := ⟨p,n,by simp,fun _ _ _ _ => Iff.rfl⟩
  have low : ¬ Admits (up J) true fin p := fun ⟨q,d,_,e⟩ => lo fin ⟨q,d,by simp,e⟩
  have a := minimum raw (lo fin)
  have b := fun s => minimum (y s fin) low
  have c := fun s => minimum (h fin) (hi s fin)
  have inc : FrameIncreasing false fin p := by
    obtain ⟨q,_,g,m⟩ := h fin
    intro X M N i e r x w
    have j : InClass false fin N := ⟨by simp,i.2⟩
    exact (m X N j x).mp (positive_interp _ M N e r q (g rfl) Empty.elim x ((m X M i x).mpr w))
  have d : Admits J true fin p → P :=
    fun z => Classical.byContradiction (fun k => (c k).1.2 J lt z)
  refine ⟨inc,a.1,a.2,fun s => (b s).2,fun s => (c s).2,h fin,⟨fun s => y s fin,d⟩,
    ⟨fun s => (b s).1,?_⟩,⟨fun s => (c s).1,fun k t => k.2 J lt (y t fin)⟩⟩
  rintro ⟨⟨I,v,z⟩,_⟩
  exact Classical.byContradiction (fun k => (c k).1.2 I (by omega) z)

end OrderedGraph
end Index
