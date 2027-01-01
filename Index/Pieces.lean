module
public import Index.Languages
@[expose] public section
namespace Index
open scoped Classical
variable {A B : Type}

theorem build_nil (A : Type) : Builds (fun P : List A → Prop => P []) := by
  intro B f
  let D : Reader B Bool := ⟨true,fun _ _ => false,fun b => b = true⟩
  have no : ∀ w, List.foldl D.next false w = false := by
    intro w
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  refine ⟨fun w => w = [],⟨_,inferInstance,D,?_⟩,by intro P; simp⟩
  intro w
  cases w with
  | nil => exact iff_of_true rfl rfl
  | cons a w => exact iff_of_false (fun e => Bool.false_ne_true ((no w).symm.trans e)) (by simp)

theorem build_one (a : A) : Builds (fun P => P [a]) := by
  intro B f
  let D : Reader B (Option Bool) := {
    start := none
    next := fun s b => some (decide (s = none ∧ b = f a))
    final := fun s => s = some true }
  have no : ∀ w b, List.foldl D.next (some b) w = some true ↔ b = true ∧ w = [] := by
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      intro b
      rw [List.foldl_cons]
      rw [show D.next (some b) x = some false by simp [D],ih]
      simp
  refine ⟨fun w => w = [f a],⟨_,inferInstance,D,?_⟩,by intro P; simp⟩
  intro w
  cases w with
  | nil => exact iff_of_false (by simp [Reads,D]) (by simp)
  | cons x w =>
    change w.foldl D.next (some (decide ((none : Option Bool) = none ∧ x = f a))) = some true ↔ _
    simp [no]

theorem build_fixed (x : List A) : Builds (fun P => P x) := by
  induction x with
  | nil => exact build_nil _
  | cons a x ih => exact build_cat (build_one a) ih

theorem build_many (f : A → B) : Builds (fun P => ∃ x : List A, P (x.map f)) := by
  intro C g
  let L := fun w : List C => ∀ c ∈ w, ∃ a, g (f a) = c
  let D : Reader C Prop := ⟨True,fun p c => p ∧ ∃ a, g (f a) = c,id⟩
  have e : ∀ w p, List.foldl D.next p w ↔ p ∧ L w := by
    intro w
    induction w with
    | nil => simp [L]
    | cons x w ih =>
      intro p
      rw [List.foldl_cons,ih]
      simp [D,L,and_assoc]
  refine ⟨L,⟨_,inferInstance,D,fun w => (e w True).trans (by simp)⟩,?_⟩
  intro P
  constructor
  · rintro ⟨x,h⟩
    refine ⟨_,?_,h⟩
    intro c m
    obtain ⟨b,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp r
    exact ⟨a,rfl⟩
  · rintro ⟨w,h,p⟩
    suffices ∃ x, (List.map f x).map g = w by
      obtain ⟨x,rfl⟩ := this
      exact ⟨x,p⟩
    clear p
    induction w with
    | nil => exact ⟨[],rfl⟩
    | cons c w ih =>
      obtain ⟨a,rfl⟩ := h c List.mem_cons_self
      obtain ⟨x,rfl⟩ := ih (fun d m => h d (List.mem_cons_of_mem _ m))
      exact ⟨a::x,rfl⟩

theorem build_rep (a : A) : Builds (fun P => ∃ n, P (List.replicate n a)) := by
  apply build_eq (build_many (fun _ : Unit => a))
  intro P
  constructor
  · rintro ⟨x,e⟩
    exact ⟨x.length,by simpa using e⟩
  · rintro ⟨n,e⟩
    exact ⟨List.replicate n (),by simpa using e⟩

theorem build_plus (a : A) : Builds (fun P => ∃ n, 0 < n ∧ P (List.replicate n a)) := by
  apply build_eq (build_cat (build_one a) (build_rep a))
  intro P
  exact ⟨fun ⟨n,e⟩ => ⟨n+1,by omega,by simpa only [List.replicate_succ,List.singleton_append] using e⟩,
    fun ⟨n,h,e⟩ => ⟨n-1,by simpa only [List.singleton_append,← List.replicate_succ,Nat.sub_add_cancel h] using e⟩⟩

theorem build_duo (a b : A) : Builds (fun P => ∃ i j, 0 < i+j ∧
    P (List.replicate i a ++ List.replicate j b)) := by
  apply build_eq (build_or (build_cat (build_plus a) (build_rep b))
    (build_cat (build_rep a) (build_plus b)))
  intro P
  constructor
  · rintro (⟨i,h,j,e⟩|⟨i,j,h,e⟩) <;> exact ⟨i,j,by omega,e⟩
  · rintro ⟨i,j,h,e⟩
    by_cases d : 0 < i
    · exact Or.inl ⟨i,d,j,e⟩
    · exact Or.inr ⟨i,j,by omega,e⟩

end Index
