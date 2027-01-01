module
public import Index.PositiveOps
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A Q : Type} [Fintype A]

def readCode (B : Test J (A × Bool) Q) : Test J (Signals Bool A) Q where
  delta q a P := ∃ i, a.2 i ∧ B.delta q (i,a.1) P
  mono _ _ _ _ m := fun ⟨i,y,p⟩ => ⟨i,y,B.mono _ _ _ _ m p⟩

theorem ordered_code {H : Tree (A × Bool) → Prop} [Fintype Q] (B : Test J (A × Bool) Q)
    (q : Q) (e : ∀ t, Accept B q t ↔ H t) (R : Bool → Bool → Prop)
    (inc : ∀ a b, R a b → a = true → b = true)
    (pos : ∀ r i a b, R a b → ∀ P, B.delta r (i,a) P → B.delta r (i,b) P) :
    OrderedLanguage R J (codedBit H) := by
  let K := fun i : A => fun t : Tree Bool => t (place i) = true
  have ok : ∀ i, OrderedLanguage R J (K i) :=
    fun i => ordered_address R J (· = true) inc (place i)
  have all := ordered_all ok (fun v => ∃ a, v a) (fun _ _ m ⟨a,t⟩ => ⟨a,m _ t⟩)
  have clash := ordered_some ok (fun v => ∃ a b, v a ∧ v b ∧ a ≠ b)
    (fun _ _ m ⟨a,b,r,s,n⟩ => ⟨a,b,m _ r,m _ s,n⟩)
  have test := ordered_queries (readCode B) q
    (fun _ _ _ _ _ m ⟨i,y,p⟩ => ⟨i,m _ y,p⟩)
    (fun r a b m v P ⟨i,y,p⟩ => ⟨i,y,pos r i a b m P p⟩) ok
  apply ordered_iff (ordered_and all (ordered_or clash test))
  intro t
  let P : Bits A := fun u => (sample K t u).2
  change ((∀ u, ∃ a, P u a) ∧ (Collision P ∨ Accept (readCode B) q (sample K t))) ↔
    ((∀ u, ∃ a, P u a) ∧ (Collision P ∨ ∃ x : Tree A, Full P x ∧ H (fun u => (x u,t (slot u)))))
  refine and_congr_right (fun cover => ?_)
  by_cases n : Collision P
  · exact iff_of_true (.inl n) (.inl n)
  simp only [n,false_or]
  have sim : ∀ x, Full P x → (Accept (readCode B) q (sample K t) ↔
      H (fun u => (x u,t (slot u)))) := by
    intro x w
    rw [← e]
    apply embed (run_bound B _) id Function.injective_id _ ([],q)
    intro z Y
    constructor
    · exact fun p => ⟨x z.1,w z.1,p⟩
    · rintro ⟨i,l,p⟩
      have a := (unique_track n w z.1 i).mp l
      subst i
      exact p
  constructor
  · choose x w using cover
    exact fun r => ⟨x,w,(sim x w).mp r⟩
  · exact fun ⟨x,w,r⟩ => (sim x w).mpr r

theorem coded_positive {H : Tree (A × Bool) → Prop} (h : PositiveBitLanguage J H) :
    PositiveLetter J (codedBit H) := by
  obtain ⟨Q,f,B,q,pos,e⟩ := h
  exact letter_order.mp (ordered_code B q e letterStep (fun _ _ a _ => a.2)
    (fun r i a b m => by rw [m.1,m.2]; exact pos r i))

theorem positive_code_iff (H : Tree (A × Bool) → Prop) :
    PositiveLetter J (codedBit H) ↔ PositiveBitLanguage J H :=
  ⟨positive_pullback,coded_positive⟩

theorem coded_ordinary {H : Tree (A × Bool) → Prop} (h : Recognizes J H) :
    Recognizes J (codedBit H) := by
  obtain ⟨Q,f,B,q,e⟩ := h
  obtain ⟨S,g,C,r,_,w⟩ := ordered_code B q e (· = ·) (fun _ _ a => a ▸ id)
    (fun _ _ _ _ m => by rw [m]; exact fun _ => id)
  exact ⟨S,g,C,r,w⟩

end Index
