module
public import Index.Possible
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A Q G : Type}

theorem regular_not {P : Tree A → Prop} (r : Regular P) : Regular (fun t => ¬ P t) := by
  obtain ⟨K,h⟩ := r
  exact ⟨_,complement h⟩

theorem regular_and {P L : Tree A → Prop} (r : Regular P) (s : Regular L) :
    Regular (fun t => P t ∧ L t) := by
  obtain ⟨K,h⟩ := r
  obtain ⟨F,e⟩ := s
  let N : Band := ⟨0,K.width+F.width+2,by omega⟩
  exact ⟨N,inter (fewer (count_bound h) (by unfold N; simp; omega))
    (fewer (count_bound e) (by unfold N; simp; omega))⟩

theorem regular_forms {D : Board J → Prop} (h : Regular D) : Regular (Forms J D) := by
  obtain ⟨K,e⟩ := h
  have a : 3 ≤ (larger K).width := Nat.succ_le_succ K.both
  exact ⟨_,forms_test a (enlarge e)⟩

variable [Fintype Q] [Fintype G]

theorem possible_tests (J : Band) (M : MachineRule Q G)
    (s : Regular (Positives J M)) (t : Regular (Negatives J M)) :
    ∃ P : Bool → Board J → Prop, (∀ i, Regular (P i)) ∧
      ∀ x : Term J (Domain J M), ∀ i, P i (render (tags J) x) ↔
        Values (Positives J M) (Negatives J M) x i := by
  obtain ⟨L,l⟩ := regular_not s
  obtain ⟨R,r⟩ := regular_not t
  let K : Band := ⟨0,(up (up J)).lo+J.width+L.width+R.width+2,by omega⟩
  have each : ∀ i : Bool, Recognizes K (fun x =>
      (Positives J M x → i = true) ∧ (Negatives J M x → i = false)) := by
    intro i
    cases i
    · exact iff_language (fewer (count_bound l) (by unfold K; simp; omega)) (fun _ => by simp)
    · exact iff_language (fewer (count_bound r) (by unfold K; simp; omega)) (fun _ => by simp)
  unfold Recognizes at each
  choose X fin B p leaf using each
  choose C game using unit_games (K := K) (J := J) (by unfold K; simp; omega) rfl
  let F := evalTest B p C (fun _ => ())
  exact ⟨fun i => Accept F (.inl i),fun i => ⟨_,_,inferInstance,F,_,fun _ => Iff.rfl⟩,
    possible_exact B p C (valid_promise J M).2.1 leaf game⟩

theorem forced_regular (J : Band) (M : MachineRule Q G)
    (d : Regular (Domain J M)) (s : Regular (Positives J M)) (t : Regular (Negatives J M))
    (i : Bool) : Regular (forcedTerms M (tags J) i) := by
  obtain ⟨P,h,e⟩ := possible_tests J M s t
  obtain ⟨K,k⟩ := regular_and (regular_forms d) (regular_not (h (!i)))
  refine ⟨K,iff_language k ?_⟩
  intro u
  constructor
  · rintro ⟨⟨x,rfl⟩,n⟩
    refine ⟨x,fun j v => ?_,rfl⟩
    by_contra bad
    have eq : j = !i := by cases j <;> cases i <;> first | rfl | contradiction
    exact n ((e x _).mpr (eq ▸ v))
  · rintro ⟨x,r,rfl⟩
    refine ⟨⟨x,rfl⟩,fun a => ?_⟩
    have bad := r _ ((e x _).mp a)
    cases i <;> contradiction

theorem binary_from_promise (width : 3 ≤ J.width) (M : MachineRule Q G)
    (d : Regular (Domain J M)) (s : Regular (Positives J M)) (t : Regular (Negatives J M)) :
    ∃ L : Tree Bool → Prop, Recognizes (larger J) L ∧ (Recognizes J L ↔ Halts M) :=
  binary_from_signed width M (forced_regular J M d s t)

end Index
