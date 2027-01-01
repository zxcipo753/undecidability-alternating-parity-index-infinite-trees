module
public import Index.CutPrograms
@[expose] public section
namespace Index
namespace Effective

variable {Y : Type} {l : RowSet} {b : Stack → Cell → Bool} {e : Y → Cell}
    {G : Arena Y} {d : ℕ}

def valAt (e : Y → Cell) (w : Stack) : Val Y :=
  fun k y => (w[k]?.getD []).contains (e y) = true

theorem read_cut (cap : Bounded G (d+1)) (x : Y) (u : RowSet) (w : Stack)
    (len : w.length = d) :
    G.step x (valAt e (w ++ [u])) ↔
      (Cut G d (fun y => u.contains (e y) = true)).step x (valAt e w) := by
  have eq : ∀ k < d+1, ∀ y, valAt e (w ++ [u]) k y ↔
      if k < d then valAt e w k y else u.contains (e y) = true := by
    intro k h y
    split
    next a => simp only [valAt,List.getElem?_append_left (show k < w.length by omega)]
    next a =>
      have : k = w.length := by omega
      simp [valAt,this]
  exact ⟨cap _ _ _ (fun k h y => (eq k h y).mp),cap _ _ _ (fun k h y => (eq k h y).mpr)⟩

theorem answers_correct (hl : ∀ c, c ∈ l ↔ ∃ y, e y = c) (inj : Function.Injective e)
    (cap : Bounded G d) (v : Stack)
    (hb : ∀ x w, w.length = d → (b (w ++ v) (e x) = true ↔ G.step x (valAt e w))) (x : Y) :
    (answers l b d v).contains (e x) = true ↔ Win G true x := by
  classical
  have mem := fun x => (hl (e x)).mpr ⟨x,rfl⟩
  induction d generalizing G v x with
  | zero =>
    rw [answers,List.contains_iff_mem,List.mem_filter,and_iff_right (mem x),one_step cap]
    exact (hb x [] rfl).trans ⟨cap _ _ _ (by simp),cap _ _ _ (by simp)⟩
  | succ d ih =>
    let p := EvenP d
    let U := fun (u : RowSet) y => u.contains (e y)
    let t : Task := (d+1,v)
    let r := (calls l t).map fun s => (s,answers l b d s.2)
    have key : ∀ u ∈ subsets l, ∀ y,
        ((r.lookup (d,u :: v)).getD []).contains (e y) = p ↔
        Win (Cut G d (fun z => U u z = true)) p y := by
      intro u hu y
      have cm : (d,u :: v) ∈ calls l t := by simp [calls,t,hu]
      unfold r
      rw [List.lookup_graph (fun s => answers l b d s.2) cm,Option.getD_some]
      apply winner_bit (cut_bounded _ _ _)
      apply ih (cut_bounded _ _ _) (u :: v)
      intro z w len
      have k := hb z (w ++ [u]) (by simp [len])
      rw [List.append_assoc,List.singleton_append] at k
      exact k.trans (read_cut cap z u w len)
    let hit := (subsets l).any fun u =>
      decide (u.contains (e x) = p) && l.all fun y =>
        !decide (u.contains y = p) ||
          decide (((r.lookup (d,u :: v)).getD []).contains y = p)
    have spec : hit = true ↔ Win G p x := by
      rw [cut_certificate cap p rfl]
      simp only [hit,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
        List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
      constructor
      · rintro ⟨u,hu,s,a⟩
        exact ⟨U u,s,fun y h => (key u hu y).mp ((a _ (mem y)).resolve_left (not_not.mpr h))⟩
      · rintro ⟨f,h,g⟩
        let m := fun c => decide (∃ y, e y = c ∧ f y = true)
        let u := l.filter m
        have hu := mem_subsets l m
        have eq : U u = f := by
          funext y
          apply Bool.eq_iff_iff.mpr
          simp [U,u,mem,m,inj.eq_iff]
        refine ⟨u,hu,show U u x = p from eq.symm ▸ h,?_⟩
        intro c hc
        obtain ⟨y,rfl⟩ := (hl c).mp hc
        apply or_iff_not_imp_left.mpr
        intro a
        apply (key u hu y).mpr
        rw [eq]
        exact g y (eq ▸ (show U u y = p from not_not.mp a))
    rw [answers,List.contains_iff_mem,List.mem_filter,and_iff_right (mem x)]
    change (bif hit then p else !p) = true ↔ _
    have finish : ∀ a z : Bool, (z = true ↔ Win G a x) →
        ((bif z then a else !a) = true ↔ Win G true x) := by
      rintro (_|_) (_|_) k <;> simp at k ⊢
      · exact (determined cap x).resolve_right k
      · exact fun h => excludes h k
      · exact k
      · exact k
    exact finish p hit spec

end Effective
end Index
