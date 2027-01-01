module
public import Index.InkRegular
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

variable {I D : Type}

def subset (x y : I → Prop) := ∀ i, x i → y i

def grab (r : (I → Prop) → A → Prop) (B : Test J A Q) : Test J (I → Prop) Q where
  delta q x P := ∃ a, r x a ∧ B.delta q a P
  mono _ _ _ _ m := fun ⟨a,h,e⟩ => ⟨a,h,B.mono _ _ _ _ m e⟩

def best (r : (I → Prop) → A → Prop) (R : A → A → Prop) (t : Bits I) (x : Tree A) :=
  ∀ u, r (t u) (x u) ∧ ∀ a, r (t u) a → R a (x u)

def scanSlot (r : (I → Prop) → A → Prop) (R : A → A → Prop)
    (P : Tree A → Prop) (t : Bits I) := ∃ x, best r R t x ∧ P x

theorem scan_ordered {R : A → A → Prop} {P : Tree A → Prop}
    {r : (I → Prop) → A → Prop} {bad : Bits I → Prop}
    (inc : ∀ x y, subset x y → ∀ a, r x a → r y a)
    (chooseBest : ∀ t, ¬ bad t → (∀ u, ∃ a, r (t u) a) → ∃ x, best r R t x)
    (fail : OrderedLanguage subset J bad) (p : OrderedLanguage R J P) :
    OrderedLanguage subset J (fun t => bad t ∨ scanSlot r R P t) := by
  obtain ⟨S,f,B,q,m,e⟩ := p
  have all : OrderedLanguage subset J (fun t => ∀ u, ∃ a, r (t u) a) :=
    ⟨_,inferInstance,everywhere J (fun x => ∃ a, r x a),(),
      fun _ x y h _ z => ⟨z.1.imp (inc _ _ h),z.2⟩,all_exact _ _⟩
  have g : OrderedLanguage subset J (Accept (grab r B) q) :=
    ⟨_,f,grab r B,q,fun _ x y h _ z => z.imp (fun a => And.imp (inc _ _ h a) id),fun _ => Iff.rfl⟩
  apply ordered_iff (ordered_or fail (ordered_and all g))
  intro t
  by_cases z : bad t
  · simp [z]
  simp only [z,false_or]
  have sim : ∀ x, best r R t x → (Accept (grab r B) q t ↔ P x) := by
    intro x w
    rw [← e]
    apply embed (run_bound B _) id Function.injective_id _ ([],q)
    intro y V
    exact ⟨fun h => ⟨_,(w y.1).1,h⟩,fun ⟨a,l,h⟩ => m _ _ _ ((w y.1).2 a l) _ h⟩
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨x,w⟩ := chooseBest t z a
    exact ⟨x,w,(sim x w).mp h⟩
  · exact fun ⟨x,w,h⟩ => ⟨fun u => ⟨_,(w u).1⟩,(sim x w).mpr h⟩

abbrev Port (K : Band) (X D : Type) := Bit (Option (Letter K) ⊕ Sym X) D
abbrev Line (K : Band) (X D : Type) := Port K X D → Prop
abbrev Bundle (K : Band) (X D : Type) := Bits (Port K X D)
def tag (s : Line K X D) (a : Option (Letter K)) := s (.inl (.inl a))
def mark (s : Line K X D) (i : Bool) (a : D) := s (.inr (i,a))
def pixel (s : Line K X D) (r : Sym X) := s (.inl (.inr r))

def conflict (s : Line K X D) :=
  (∃ a b, tag s a ∧ tag s b ∧ a ≠ b) ∨ ∃ i a b, mark s i a ∧ mark s i b ∧ a ≠ b
def fault (t : Bundle K X D) := ∃ u, conflict (t u)

def supports (s : Line K X D) : Ink K X → Prop
  | .inl a => tag s (some a)
  | .inr S => tag s none ∧ ∀ i, S i → pixel s i

def atTrack (i : Bool) (s : Line K X D) := mark s i

def merged (s : Line K X D) : Option (Letter K) → Ink K X
  | none => .inr (pixel s)
  | some a => .inl a

def codeTag : Ink K X → Option (Letter K)
  | .inl a => some a
  | .inr _ => none

theorem conflict_test (J : Band) :
    OrderedLanguage subset J (fault (K := K) (X := X) (D := D)) := by
  refine ⟨_,inferInstance,somewhere J conflict,(),?_,some_exact _ _⟩
  intro _ x y h _
  apply Or.imp _ id
  rintro (⟨a,b,l,k,n⟩|⟨i,a,b,l,k,n⟩)
  · exact Or.inl ⟨a,b,h _ l,h _ k,n⟩
  · exact Or.inr ⟨i,a,b,h _ l,h _ k,n⟩

def record (P : Page K X → Prop) (t : Bundle K X D) :=
  fault t ∨ scanSlot supports below P t

theorem record_test {P : Page K X → Prop} (p : OrderedLanguage below J P) :
    OrderedLanguage subset J (record (D := D) P) := by
  apply scan_ordered _ _ (conflict_test J) p
  · rintro x y h (a|S)
    · exact h _
    · exact fun l => ⟨h _ l.1,fun i w => h _ (l.2 i w)⟩
  intro t n h
  choose x e using h
  have a (u) : tag (t u) (codeTag (x u)) := by
    have l := e u
    cases hw : x u <;> rw [hw] at l
    · exact l
    · exact l.1
  refine ⟨fun u => merged (t u) (codeTag (x u)),fun u => ?_⟩
  dsimp only
  generalize hy : codeTag (x u) = b
  have l := hy ▸ a u
  have uniq : ∀ c, tag (t u) c → c = b :=
    fun c r => Classical.byContradiction (fun z => n ⟨u,.inl ⟨c,b,r,l,z⟩⟩)
  cases b with
  | none =>
    refine ⟨⟨l,fun _ => id⟩,?_⟩
    rintro (j|S) m
    · cases uniq (some j) m
    · exact m.2
  | some y =>
    refine ⟨l,?_⟩
    rintro (j|S) m
    · exact Option.some.inj (uniq _ m)
    · cases uniq none m.1

def evidence (i : Bool) (P : Tree D → Prop) (t : Bundle K X D) :=
  fault t ∨ scanSlot (atTrack i) (· = ·) P t

theorem evidence_test (i : Bool) {P : Tree D → Prop} (p : Recognizes J P) :
    OrderedLanguage subset J (evidence (K := K) (X := X) i P) := by
  apply scan_ordered (r := atTrack i) (fun _ _ h _ => h _) _ (conflict_test J) (ordinary_order.mp p)
  intro t n h
  choose x e using h
  exact ⟨x,fun u => ⟨e u,fun a l => Classical.byContradiction
    (fun z => n ⟨u,.inr ⟨i,a,x u,l,e u,z⟩⟩)⟩⟩

variable {V : Bool → Page K X → Prop} (C : Certificates (Ink K X) D V)

def honest (t : Bundle K X D) := ∀ i, evidence i (C.correct i) t

theorem honest_test (p : ∀ i, Recognizes J (C.correct i)) :
    OrderedLanguage subset J (honest C) :=
  ordered_iff (ordered_and (evidence_test false (p false)) (evidence_test true (p true)))
    (fun _ => by simp only [honest,Bool.forall_bool])

def violation (i : Bool) (s : Line K X D) :=
  ∃ a b, supports s a ∧ mark s i b ∧ ¬ below a (C.letter i b)
def differs (i : Bool) (t : Bundle K X D) := fault t ∨ ∃ u, violation C i (t u)

theorem differs_test (J : Band) (i : Bool) : OrderedLanguage subset J (differs C i) := by
  apply ordered_or (conflict_test J)
  refine ⟨_,inferInstance,somewhere J (violation C i),(),?_,some_exact _ _⟩
  intro _ x y h _
  apply Or.imp _ id
  rintro ⟨a,b,r,k,n⟩
  refine ⟨a,b,?_,h _ k,n⟩
  cases a
  · exact h _ r
  · exact ⟨h _ r.1,fun j w => h _ (r.2 j w)⟩

end Cost
end Index
