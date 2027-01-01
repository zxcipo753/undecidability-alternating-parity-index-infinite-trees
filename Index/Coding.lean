module
public import Index.Bridge
@[expose] public section
namespace Index
open scoped Classical
variable {A Q : Type} {J : Band}

theorem address_test (J : Band) (v : Addr) (b : Bool) :
    Recognizes J (fun t : Tree Bool => t v = b) := by
  induction v using List.reverseRecOn with
  | nil => exact root_letter J (· = b)
  | append_singleton v d ih => exact descend ih d

variable [Fintype A]

noncomputable def place (a : A) := List.replicate (Fintype.equivFin A a).val false

noncomputable def code (a : A) : Tree Bool := fun v => decide (v = place a)
noncomputable def bits (t : Tree Bool) (a : A) := t (place a)

theorem place_injective : Function.Injective (place (A := A)) := by
  intro x y e
  apply (Fintype.equivFin A).injective
  apply Fin.ext
  simpa [place] using congrArg List.length e

theorem bits_injective : Function.Injective (fun a : A => bits (A := A) (code a)) := by
  intro x y e
  have p := congrFun e x
  exact place_injective (by simpa [bits,code] using p)

variable [Nonempty A]
noncomputable def symbol (A : Type) [Fintype A] [Nonempty A] :=
  Function.invFun (fun a : A => bits (A := A) (code a))

noncomputable def letterOf (A : Type) [Fintype A] [Nonempty A] (t : Tree Bool) :=
  symbol A (bits t)

theorem letter_code (a : A) : letterOf A (code a) = a :=
  Function.leftInverse_invFun bits_injective a

theorem letter_test_code (J : Band) (a : A) :
    Recognizes J (fun t => letterOf A t = a) := by
  let L := fun (i : A × Bool) (t : Tree Bool) => t (place i.1) = i.2
  let H : Positive (A × Bool) := {
    fn := fun P => ∃ x : A → Bool, symbol A x = a ∧ ∀ i, P (i,x i)
    mono := fun _ _ m ⟨x,e,p⟩ => ⟨x,e,fun i => m _ (p i)⟩ }
  apply iff_language (positive_closure (J := J) (L := L) (fun i => address_test J _ _) H)
  intro t
  constructor
  · rintro ⟨x,e,p⟩
    have y : bits t = x := funext p
    exact (congrArg (symbol A) y).trans e
  · exact fun h => ⟨bits t,h,fun _ => rfl⟩

noncomputable def binary (A : Type) [Fintype A] [Nonempty A] (t : Tree Bool) : Tree A :=
  fun u => letterOf A (subtree t (true::slot u))

noncomputable def binaryLayout (A : Type) [Fintype A] : Layout A Bool :=
  ⟨fun _ => false,fun _ => false,code⟩

theorem binary_retract (t : Tree A) : binary A (encode (binaryLayout A) t) = t := by
  funext u
  unfold binary
  rw [encode_side]
  exact letter_code _

def selectLetter (B : Test J A Q) : Test J (Signals Bool A) Q where
  delta q s P := ∃ a, s.2 a ∧ B.delta q a P
  mono _ _ _ _ m := fun ⟨a,l,e⟩ => ⟨a,l,B.mono _ _ _ _ m e⟩

theorem binary_iff (L : Tree A → Prop) (J : Band) :
    Recognizes J (fun t => L (binary A t)) ↔ Recognizes J L := by
  constructor
  · rintro ⟨Q,fin,B,q,e⟩
    refine ⟨Q,fin,collapse B (binaryLayout A),q,fun t => ?_⟩
    rw [collapse_exact]
    simpa only [binary_retract] using e (encode (binaryLayout A) t)
  · rintro ⟨Q,fin,B,q,e⟩
    let K := fun (a : A) (t : Tree Bool) => letterOf A t = a
    have m : MonotoneInput (selectLetter B) :=
      fun _ _ _ _ _ h ⟨a,l,p⟩ => ⟨a,h _ l,p⟩
    apply iff_language (compile_queries (K := K) m q (letter_test_code J))
    intro t
    apply Iff.trans _ (e (binary A t))
    apply embed (run_bound B (binary A t)) id Function.injective_id _ ([],q)
    intro x P
    constructor
    · exact fun h => ⟨_,rfl,h⟩
    · rintro ⟨a,l,h⟩
      change binary A t x.1 = a at l
      subst a; exact h

omit [Nonempty A] in
theorem binary_cover (width : 3 ≤ J.width) {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    (test : Recognizes J U) (reg : ∀ i, Regular (V i))
    (sub : ∀ i x, V i x → U x) (dis : ∀ x, V false x → ¬ V true x) :
    ∃ L : Tree Bool → Prop, Recognizes (larger J) L ∧ (Recognizes J L ↔ Feasible J U V) := by
  obtain ⟨L,h,e⟩ := cover_to_index width test reg sub dis
  have : Nonempty (Letter J) := ⟨pad J⟩
  exact ⟨_,(binary_iff L _).mpr h,(binary_iff L J).trans e⟩

end Index
