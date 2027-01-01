module
public import Index.Width
@[expose] public section
namespace Index

variable {A : Type} {J : Band}

theorem shift_exclusion (J : Band) : ¬ Recognizes (up J) (fun g : Board J => W g) := by
  intro h
  apply strictness (up J)
  apply iff_language (L := (fun g : Board J => W g)) h
  intro g
  have eq : dualGame (dualGame (J := J) g) = g := by
    funext u
    simp [dualGame]
    rfl
  have d := dual_iff (dualGame (J := J) g)
  rw [eq,dual_iff,not_not] at d
  exact d.symm

def tag (L R : Tree Bool → Prop) (t : Tree Bool) :=
  if t [] then R (subtree t [false]) else L (subtree t [false])

theorem tag_exact (L R : Tree Bool → Prop) (J : Band) :
    Recognizes J (tag L R) ↔ Recognizes J L ∧ Recognizes J R := by
  constructor
  · rintro ⟨Q,fin,B,q,e⟩
    have h : ∀ b : Bool, Recognizes J (if b then R else L) := by
      intro b
      obtain ⟨C,c⟩ := section_bound B q b (fun _ => True)
      refine ⟨_,inferInstanceAs (Fintype (Option Q)),C,none,fun x => ?_⟩
      have step : ∀ y, Accept B q (joinAt b x y) ↔ (if b then R else L) x := by
        intro y
        rw [e,tag,join_children]
        change (if b then R x else L x) ↔ _
        cases b <;> rfl
      rw [c]
      exact ⟨fun ⟨y,_,t⟩ => (step y).mp t,fun t => ⟨x,trivial,(step x).mpr t⟩⟩
    exact ⟨h false,h true⟩
  · rintro ⟨l,r⟩
    apply iff_language (union_test
      (inter (root_letter J (· = true)) (descend r false))
      (inter (root_letter J (· = false)) (descend l false)))
    intro t
    unfold tag
    cases t [] <;> simp

theorem tagged_width (L : Tree Bool → Prop) (h : Recognizes (larger J) L) :
    ∃ P : Tree Bool → Prop, Recognizes (larger J) P ∧
      (∀ n < J.width, ¬ AtMost P n) ∧ (AtMost P J.width ↔ Recognizes J L) ∧
      AtMost P (J.width+1) := by
  have : Nonempty (Letter J) := ⟨pad J⟩
  let R := fun t => W (J := J) (binary (Letter J) t)
  have low : Recognizes J R := (binary_iff _ _).mpr (game_test J)
  have no : ¬ Recognizes (up J) (tag L R) := by
    intro a
    exact shift_exclusion J ((binary_iff (fun g : Board J => W g) _).mp ((tag_exact _ _ _).mp a).2)
  have yes := (tag_exact L R _).mpr ⟨h,enlarge low⟩
  exact ⟨_,yes,fun _ lt p => no (fewer p lt),
    ⟨fun p => ((tag_exact _ _ _).mp ((either_band (J := J) p).resolve_right no)).1,
      fun l => count_bound ((tag_exact _ _ _).mpr ⟨l,low⟩)⟩,count_bound yes⟩

def Minimum (L : Tree A → Prop) (n : ℕ) := AtMost L n ∧ ∀ m < n, ¬ AtMost L m

theorem cover_gap [Fintype A] {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    (width : 3 ≤ J.width) (test : Recognizes J U) (reg : ∀ i, Regular (V i))
    (sub : ∀ i x, V i x → U x) (dis : ∀ x, V false x → ¬ V true x) :
    ∃ P : Tree Bool → Prop, Recognizes (larger J) P ∧
      (Minimum P J.width ↔ Feasible J U V) ∧
      (Minimum P (J.width+1) ↔ ¬ Feasible J U V) := by
  obtain ⟨L,h,e⟩ := binary_cover width test reg sub dis
  obtain ⟨P,t,low,m,high⟩ := tagged_width L h
  have eq := m.trans e
  refine ⟨P,t,⟨fun a => eq.mp a.1,fun a => ⟨eq.mpr a,low⟩⟩,
    ⟨fun a y => a.2 _ (Nat.lt_succ_self _) (eq.mpr y),fun n => ⟨high,?_⟩⟩⟩
  intro i lt u
  rcases (Nat.le_of_lt_succ lt).eq_or_lt with rfl|l
  · exact n (eq.mp u)
  · exact low _ l u

end Index
