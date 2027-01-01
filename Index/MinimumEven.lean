module
public import Index.FrameAlphabet
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {A Q X : Type}

def LowGood (b : Bool) (p : ℕ → ℕ) :=
  ∃ k, (∃ m, ∀ i ≥ m, k ≤ p i) ∧ Often (fun i => p i = k) ∧ EvenP k = b

structure LowRegion (G : Arena X) (b : Bool) where
  dom : X → Prop
  edge : X → Val X
  play : ∀ x, dom x → Move G b x (edge x)
  stay : ∀ x k y, edge x k y → dom y
  parity : ∀ (p : ℕ → X) (c : ℕ → ℕ), (∀ i, edge (p i) (c i) (p (i+1))) → LowGood b c

def MinAccept (B : Test J A Q) (q : Q) (t : Tree A) :=
  ∃ R : LowRegion (run B t) true, R.dom ([],q)

def MinRecognizes (J : Band) (L : Tree A → Prop) :=
  ∃ (Q : Type) (_ : Fintype Q) (B : Test J A Q) (q : Q), ∀ t, MinAccept B q t ↔ L t

theorem flip_parity {c : ℕ} (ev : c % 2 = 0) {p q : ℕ → ℕ} (r : ∀ i, p i + q i = c)
    (b : Bool) : Good b p ↔ LowGood b q := by
  have parity (k : ℕ) (le : k ≤ c) : EvenP (c-k) = EvenP k := by
    unfold EvenP
    exact decide_eq_decide.mpr (by omega)
  constructor
  · rintro ⟨k,⟨⟨m,f⟩,h⟩,v⟩
    obtain ⟨i,_,e⟩ := h 0
    refine ⟨c-k,⟨m,fun j l => by have := f j l; have := r j; omega⟩,?_,
      (parity k (by have := r i; omega)).trans v⟩
    intro j
    obtain ⟨a,x,y⟩ := h j
    exact ⟨a,x,by have := r a; omega⟩
  · rintro ⟨k,⟨m,f⟩,h,v⟩
    obtain ⟨i,_,e⟩ := h 0
    refine ⟨c-k,⟨⟨m,fun j l => by have := f j l; have := r j; omega⟩,?_⟩,
      (parity k (by have := r i; omega)).trans v⟩
    intro j
    obtain ⟨a,x,y⟩ := h j
    exact ⟨a,x,by have := r a; omega⟩

theorem flip_accept {c : ℕ} (ev : c % 2 = 0) (f : Color J → Color K)
    (r : ∀ i, color J i + color K (f i) = c)
    (B : Test J A Q) (q : Q) (t : Tree A) :
    MinAccept (widen B f) q t ↔ Accept B q t := by
  constructor
  · rintro ⟨R,w⟩
    let E := fun x k y => ∃ i, k = color J i ∧ R.edge x (color K (f i)) y
    refine ⟨⟨R.dom,E,?_,?_,?_⟩,w⟩
    · intro x u
      exact B.mono _ _ _ _ (fun z h => ⟨_,rfl,h⟩) (R.play x u)
    · rintro _ _ _ ⟨_,_,h⟩
      exact R.stay _ _ _ h
    · intro p g h
      choose i k e using h
      exact (flip_parity ev (fun j => (congrArg (· + color K (f (i j))) (k j)).trans (r _)) _).mpr
        (R.parity p _ e)
  · rintro ⟨R,w⟩
    let E := fun x k y => ∃ i, k = color K (f i) ∧ R.edge x (color J i) y
    refine ⟨⟨R.dom,E,?_,?_,?_⟩,w⟩
    · intro x u
      exact B.mono _ _ _ _ (fun z h => ⟨_,rfl,h⟩) (R.play x u)
    · rintro _ _ _ ⟨_,_,h⟩
      exact R.stay _ _ _ h
    · intro p g h
      choose i k e using h
      rw [funext k]
      exact (flip_parity ev (fun j => r (i j)) _).mp (R.parity p _ e)

theorem mirror_band {c : ℕ} (ev : c % 2 = 0) (size : J.width = K.width)
    (lo : J.lo + K.lo + J.width = c+1) (L : Tree A → Prop) :
    MinRecognizes K L ↔ Recognizes J L := by
  let f := fun i : Color J => (⟨J.width-1-i.val,by omega⟩ : Color K)
  let g := fun i : Color K => (⟨J.width-1-i.val,by omega⟩ : Color J)
  have r (i) : color J i + color K (f i) = c := by simp only [color,f]; omega
  constructor
  · rintro ⟨Q,b,B,q,h⟩
    refine ⟨Q,b,widen B g,q,fun t => ?_⟩
    rw [← flip_accept ev f r,← h]
    have fg (i) : f (g i) = i := by apply Fin.ext; simp only [f,g]; omega
    have eq : widen (widen B g) f = B := by
      cases B
      simp [widen,fg]
    rw [eq]
  · rintro ⟨Q,b,B,q,h⟩
    exact ⟨Q,b,widen B f,q,fun t => (flip_accept ev f r B q t).trans (h t)⟩

theorem minimum_even_reflection (K : Band) (c : ℕ) (ev : c % 2 = 0)
    (high : K.lo + K.width ≤ c+1) (L : Tree A → Prop) :
    MinRecognizes K L ↔ Recognizes ⟨c+1-K.lo-K.width,K.width,K.both⟩ L :=
  mirror_band (K := K) (J := ⟨c+1-K.lo-K.width,K.width,K.both⟩) ev rfl (by change c+1-K.lo-K.width + K.lo + K.width = c+1; omega) L

end Index
