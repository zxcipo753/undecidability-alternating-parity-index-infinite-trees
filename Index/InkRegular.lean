module
public import Index.InkCover
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
variable {Q G X : Type} {J : Band}

theorem regular_layouts {D : Page J X → Prop} (h : Regular D) : Regular (Layouts J D) := by
  obtain ⟨K,e⟩ := h
  exact ⟨_,ink_forms_test (Nat.succ_le_succ K.both) (enlarge e)⟩

theorem ink_labels (J : Band) {L : List X → Prop} (h : WordRegular (Tagged L)) :
    Regular (prints J (fun d => ∃ i x, L x ∧ d = principal (tagWord i x))) := by
  obtain ⟨S,f,B,e⟩ := h
  refine ⟨J,iff_language (print_exact J J B) ?_⟩
  intro t
  apply exists_congr
  intro d
  simp only [e,Tagged]
  exact and_congr_left fun _ => ⟨fun ⟨_,⟨i,x,l,rfl⟩,p⟩ => ⟨i,x,l,p⟩,
    fun ⟨i,x,l,p⟩ => ⟨_,⟨i,x,l,rfl⟩,p⟩⟩

theorem ink_possible (J : Band) (M : MachineRule Q G)
    (s : Regular (startInk J M)) (t : Regular (endInk J Q G)) :
    ∃ P : Bool → SheetTree J Q G → Prop, (∀ i, Regular (P i)) ∧
      ∀ x : Term J (Readable J M), ∀ i, P i (render (stamps J _) x) ↔
        Values (startInk J M) (endInk J Q G) x i := by
  obtain ⟨L,l⟩ := regular_not s
  obtain ⟨R,r⟩ := regular_not t
  let K : Band := ⟨0,(up (up J)).lo+J.width+L.width+R.width+2,by omega⟩
  have each : ∀ i : Bool, Recognizes K (fun x =>
      (startInk J M x → i = true) ∧ (endInk J Q G x → i = false)) := by
    intro i
    cases i
    · exact iff_language (fewer (count_bound l) (by unfold K; simp; omega)) (fun _ => by simp)
    · exact iff_language (fewer (count_bound r) (by unfold K; simp; omega)) (fun _ => by simp)
  unfold Recognizes at each
  choose X fin B p leaf using each
  choose C game using unit_games (K := K) (J := J) (by unfold K; simp; omega) rfl
  let F := evalTest B p C (fun _ => ())
  exact ⟨fun i => Accept F (.inl i),fun i => ⟨_,_,inferInstance,F,_,fun _ => Iff.rfl⟩,
    possible_exact B p C (ink_disjoint J M) leaf game⟩

theorem ink_regular (J : Band) (M : MachineRule Q G)
    (d : Regular (Readable J M)) (s : Regular (startInk J M)) (t : Regular (endInk J Q G))
    (i : Bool) : Regular (SignedInk J M i) := by
  obtain ⟨P,h,e⟩ := ink_possible J M s t
  obtain ⟨K,k⟩ := regular_and (regular_layouts d) (regular_not (h (!i)))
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


theorem signed_ink_regular [Fintype Q] [Fintype G] (J : Band) (M : MachineRule Q G)
    (i : Bool) : Regular (SignedInk J M i) := by
  apply ink_regular J M _ (ink_labels J (tagged_regular (build_start M)))
    (ink_labels J (tagged_regular (build_errors Q G))) i
  obtain ⟨S,f,B,e⟩ := legal_regular M
  refine ⟨J,iff_language (print_exact J J B) ?_⟩
  intro t
  simp only [e]
  rfl

end Cost
end Index
