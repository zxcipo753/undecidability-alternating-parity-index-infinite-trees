module
public import Index.Forced
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {A I G : Type}

theorem literal (J : Band) (a : A) : Recognizes J (fun t => t = fun _ => a) := by
  refine ⟨_,inferInstance,everywhere J (· = a),(),fun t => ?_⟩
  exact (all_exact _ _ _).trans ⟨fun h => funext h,fun h u => congrFun h u⟩

theorem join_parts {a : A} {l r : Tree A} :
    joinAt a l r [] = a ∧ subtree (joinAt a l r) [false] = l ∧
      subtree (joinAt a l r) [true] = r :=
  ⟨rfl,join_children _ _ _ false,join_children _ _ _ true⟩

def Shape (J : Band) : List I → Board J → Prop
  | [], t => t = fun _ => pad J
  | _::l, t => t [] = pad J ∧ Shape J l (subtree t [true])

theorem shape_test (K J : Band) (l : List I) : Recognizes K (Shape J l) := by
  induction l with
  | nil => exact literal _ _
  | cons a l ih =>
    exact inter (root_letter _ (· = pad J)) (descend ih true)

theorem shape_hub (g : I → Board J) (l : List I) : Shape J l (hub (pad J) g l) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact ⟨rfl,by rw [hub,join_children,ite_eq_left rfl]; exact ih⟩

theorem rebuild_hub (l : List I) (n : l.Nodup) (t : Board J) (h : Shape J l t) :
    ∀ g : I → Board J, (∀ i ∈ l, probe i l t = g i) → hub (pad J) g l = t := by
  induction l generalizing t with
  | nil => exact fun _ _ => h.symm
  | cons a l ih =>
    intro g e
    obtain ⟨r,w⟩ := List.nodup_cons.mp n
    have first := e a List.mem_cons_self
    simp only [probe,ite_true] at first
    have rest : ∀ i ∈ l, probe i l (subtree t [true]) = g i := by
      intro i m
      have ne : i ≠ a := fun z => r (z ▸ m)
      simpa only [probe,ite_eq_right ne] using e i (List.mem_cons_of_mem a m)
    rw [hub,ih w _ h.2 g rest,← first,← h.1]
    exact join_rebuild _

variable [Fintype G]

def ExactSide (J : Band) (z : Sym G) (t : Board J) :=
  ∃ g, (∀ i, W (g i) ↔ orderSym i z) ∧ t = hub (pad J) g Finset.univ.toList

theorem side_exact_test (J : Band) (z : Sym G) : Recognizes (larger J) (ExactSide J z) := by
  let l := (Finset.univ : Finset (Sym G)).toList
  let F : Positive (Sym G) := ⟨fun v => ∀ i, v i,fun _ _ m p i => m i (p i)⟩
  let L := fun i (t : Board J) => W (probe i l t) ↔ orderSym i z
  have each : ∀ i, Recognizes (larger J) (L i) := by
    intro i
    by_cases h : orderSym i z
    · exact iff_language (enlarge (probe_test J i l)) (fun _ => by simp [L,h])
    · exact iff_language (enlarge_not (probe_test J i l)) (fun _ => by simp [L,h])
  apply iff_language (inter (shape_test _ J l) (positive_closure each F))
  intro t
  constructor
  · rintro ⟨h,e⟩
    exact ⟨fun i => probe i l t,e,(rebuild_hub l (Finset.nodup_toList _) t h _ (fun _ _ => rfl)).symm⟩
  · rintro ⟨g,e,rfl⟩
    refine ⟨shape_hub _ _,?_⟩
    change ∀ i, W (probe i l (hub (pad J) g l)) ↔ orderSym i z
    intro i
    rw [probe_hub _ _ _ _ (by simp [l])]
    exact e i

theorem tree_of_spine {z : List (Sym G)} {t : Board J} {L : List (Sym G) → Prop}
    (p : Spine J z t) (h : L z) : wordTree J L t := by
  suffices ∃ g : ℕ → Sym G → Board J, (∀ i (m : i < z.length) a, W (g i a) ↔ orderSym a z[i]) ∧
      t = ((List.range z.length).foldr (fun i x =>
        joinAt (pad J) x (hub (pad J) (g i) Finset.univ.toList)) (fun _ => (false,base J))) by
    obtain ⟨g,w,e⟩ := this
    exact ⟨z,g,h,w,e⟩
  clear h
  induction p with
  | stop => exact ⟨fun _ _ _ => pad J,fun i m => by simp at m,rfl⟩
  | @cons a z t g bits tail ih =>
    obtain ⟨r,e,rfl⟩ := ih
    refine ⟨fun i => Nat.casesOn i g r,?_,?_⟩
    · rintro (_|i) m x
      · exact bits _
      · exact e i (by simpa using m) x
    · rw [List.length_cons,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
      rfl

end Index
