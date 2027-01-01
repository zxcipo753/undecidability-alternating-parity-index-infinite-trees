module
public import Index.Collision
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A Q R : Type}

def BitPositive (B : Test J (A × Bool) Q) :=
  ∀ q a P, B.delta q (a,false) P → B.delta q (a,true) P

def PositiveBitLanguage (J : Band) (L : Tree (A × Bool) → Prop) :=
  ∃ (Q : Type) (_ : Fintype Q) (B : Test J (A × Bool) Q) (q : Q),
    BitPositive B ∧ ∀ t, Accept B q t ↔ L t

def PositiveLetter (J : Band) (L : Tree Bool → Prop) :=
  ∃ (Q : Type) (_ : Fintype Q) (B : Test J Bool Q) (q : Q),
    (∀ r P, B.delta r false P → B.delta r true P) ∧ ∀ t, Accept B q t ↔ L t

noncomputable def visible (L : Tree A → Prop) (t : Tree A) : Tree (A × Bool) :=
  fun u => (t u,decide (L (subtree t u)))

-- The query starts at the current node. Its exits are disjoint
-- from the continuing states, including when they use the same child.
def substituteBit (B : Test J (A × Bool) Q) (C : Test J A R) (r : R) :
    Test J A (Q ⊕ R) where
  delta q a P :=
    let v := fun z => C.delta z a (fun w => P (w.1,.inr w.2.1,w.2.2))
    match q with
    | .inr z => v z
    | .inl s => ∃ b, (b = true → v r) ∧ B.delta s (a,b) (fun w => P (w.1,.inl w.2.1,w.2.2))
  mono q a P T m := by
    cases q with
    | inr => exact C.mono _ _ _ _ (fun _ => m _)
    | inl =>
      rintro ⟨b,h,g⟩
      exact ⟨b,fun t => C.mono _ _ _ _ (fun _ => m _) (h t),B.mono _ _ _ _ (fun _ => m _) g⟩

variable {B : Test J (A × Bool) Q} {C : Test J A R} {r : R} {t : Tree A} {L : Tree A → Prop}

theorem substitute_win (pos : BitPositive B) (e : ∀ x, Accept C r x ↔ L x)
    {b : Bool} {q : Q} (h : Win (run (substituteBit B C r) t) b ([],.inl q)) :
    Win (run B (visible L t)) b ([],q) := by
  let T := substituteBit B C r
  let f : Pos Q → Pos (Q ⊕ R) := fun z => (z.1,.inl z.2)
  let g : Pos R → Pos (Q ⊕ R) := fun z => (z.1,.inr z.2)
  have correct : ∀ u, Win (run T t) true (u,.inr r) ↔ (visible L t u).2 = true := by
    intro u
    have inj : Function.Injective g := by rintro ⟨_,_⟩ ⟨_,_⟩; simp [g]
    rw [show (visible L t u).2 = true ↔ L (subtree t u) from decide_eq_true_iff]
    exact (embed (H := run T t) (run_bound C t) g inj (fun _ _ => Iff.rfl) (u,r)).trans
      ((subtree_exact C t u r).trans (e _))
  obtain ⟨P,m⟩ := h
  refine ⟨⟨fun z => P.dom (f z),fun z k y => P.edge (f z) k (f y),?_,
    fun _ _ _ a => P.stay _ _ _ a,fun u k a => P.parity (f ∘ u) k a⟩,m⟩
  rintro ⟨u,s⟩ d
  have play := P.play _ d
  cases b
  · intro bad
    apply play
    refine ⟨(visible L t u).2,?_,bad⟩
    intro yes
    have w := (one_step (run_bound T t) _).mp ((correct u).mpr yes)
    exact C.mono _ _ _ _ (fun _ a z => excludes a ⟨P,P.stay _ _ _ z⟩) w
  · obtain ⟨a,check,runB⟩ := play
    have le : a = true → (visible L t u).2 = true := by
      intro y
      apply (correct u).mp
      apply (one_step (run_bound T t) _).mpr
      exact C.mono _ _ _ _ (fun _ z => ⟨P,P.stay _ _ _ z⟩) (check y)
    have inc : ∀ i j : Bool, (i = true → j = true) → ∀ V,
        B.delta s (t u,i) V → B.delta s (t u,j) V := by
      rintro (_|_) (_|_) h
      · exact fun _ => id
      · exact pos s (t u)
      · exact False.elim (Bool.false_ne_true (h rfl))
      · exact fun _ => id
    exact inc a _ le _ runB

theorem substitute_positive {H : Tree (A × Bool) → Prop}
    (h : PositiveBitLanguage J H) (test : Recognizes J L) :
    Recognizes J (fun t => H (visible L t)) := by
  obtain ⟨Q,i,B,q,pos,w⟩ := h
  obtain ⟨R,j,C,r,e⟩ := test
  refine ⟨_,inferInstance,substituteBit B C r,.inl q,fun t => ?_⟩
  dsimp only
  rw [← w]
  exact ⟨substitute_win (b := true) pos e,fun p =>
    (determined (run_bound _ _) _).resolve_right (fun z => excludes p (substitute_win pos e z))⟩

-- In a binary block the head carries the exposed bit. The ordinary
-- letter has one slot per value on the side, independently of it.
noncomputable def bitLayout (A : Type) [Fintype A] : Layout (A × Bool) Bool :=
  ⟨Prod.snd,fun _ => false,fun z => code z.1⟩

def codedBit (H : Tree (A × Bool) → Prop) [Fintype A] (t : Tree Bool) :=
  let P := fun u a => bits (subtree t (true::slot u)) (a : A) = true
  (∀ u, ∃ a, P u a) ∧ (Collision P ∨
    ∃ x : Tree A, Full P x ∧ H (fun u => (x u,t (slot u))))

theorem bit_retract [Fintype A] (H : Tree (A × Bool) → Prop) (t : Tree (A × Bool)) :
    codedBit H (encode (bitLayout A) t) ↔ H t := by
  let x := fun u => (t u).1
  have eq : (fun u a => bits (subtree (encode (bitLayout A) t) (true::slot u)) (a : A) = true) =
      exactTrack x := by
    funext u a
    apply propext
    rw [encode_side]
    change decide (place a = place (x u)) = true ↔ x u = a
    rw [decide_eq_true_eq,place_injective.eq_iff,eq_comm]
  unfold codedBit
  dsimp only
  rw [eq]
  constructor
  · rintro ⟨_,c|⟨y,h,w⟩⟩
    · exact False.elim (exact_clean _ c)
    · have e := (exact_full _ _).mp h
      subst y
      simpa only [encode_head,bitLayout,x] using w
  · intro h
    refine ⟨fun u => ⟨x u,by rw [encode_side]; exact decide_eq_true rfl⟩,Or.inr ⟨x,(exact_full x x).mpr rfl,?_⟩⟩
    simpa only [encode_head,bitLayout,x] using h

theorem positive_pullback [Fintype A] {H : Tree (A × Bool) → Prop}
    (h : PositiveLetter J (codedBit H)) : PositiveBitLanguage J H := by
  obtain ⟨Q,i,B,q,pos,e⟩ := h
  refine ⟨_,i,collapse B (bitLayout A),q,fun r a P => pos r _,fun t => ?_⟩
  rw [collapse_exact,e,bit_retract]

def BitIncreasing (H : Tree (A × Bool) → Prop) :=
  ∀ (x : Tree A) (p q : Tree Bool), (∀ u, p u = true → q u = true) →
    H (fun u => (x u,p u)) → H (fun u => (x u,q u))

theorem coded_increasing [Fintype A] {H : Tree (A × Bool) → Prop}
    (h : BitIncreasing H) (s t : Tree Bool) (m : ∀ u, s u = true → t u = true) :
    codedBit H s → codedBit H t := by
  rintro ⟨all,c|⟨x,f,p⟩⟩
  · obtain ⟨u,a,b,i,j,n⟩ := c
    exact ⟨fun v => (all v).imp (fun _ => m _),Or.inl ⟨u,a,b,m _ i,m _ j,n⟩⟩
  · exact ⟨fun v => (all v).imp (fun _ => m _),Or.inr ⟨x,fun u => m _ (f u),
      h x (s ∘ slot) (t ∘ slot) (fun _ => m _) p⟩⟩

end Index
