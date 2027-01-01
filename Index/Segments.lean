module
public import Index.Pieces
@[expose] public section
namespace Index
open scoped Classical
variable {G A Q : Type}

def segment (f : G → A) (t : ℕ → G) (k n : ℕ) :=
  (List.range n).map (fun i => f (t (k+i)))

theorem segment_spec (g : G) (f : G → A) (x : List G) (k : ℕ) (t : ℕ → G)
    (h : ∀ i < x.length, t (k+i) = x.getD i g) : segment f t k x.length = x.map f := by
  apply List.ext_getElem (by simp [segment])
  intro i l _
  have m : i < x.length := by simpa [segment] using l
  simp [segment,h i m,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem m]

theorem build_sides (g : G) (f : G → A) (k : ℕ) (mid : List A) (free : Bool) :
    Builds (fun P => ∃ n m t, (free = true ∨ n = 0) ∧
      P (segment f t 0 n ++ mid ++ segment f t (n+k) m)) := by
  have left : Builds (fun P => ∃ x : List G, (free = true ∨ x.length = 0) ∧ P (x.map f)) := by
    cases free
    · exact build_eq (build_nil A) (by intro P; simp)
    · exact build_eq (build_many f) (by intro P; simp)
  apply build_eq (build_cat (build_cat left (build_fixed mid)) (build_many f))
  intro P
  constructor
  · rintro ⟨x,a,y,h⟩
    let t := fun i => if i < x.length then x.getD i g else y.getD (i-(x.length+k)) g
    have r := segment_spec g f x 0 t (by intro i l; simp [t,l])
    have s := segment_spec g f y (x.length+k) t (by
      intro i _
      simp [t,show ¬ x.length+k+i < x.length by omega])
    exact ⟨x.length,y.length,t,a,by rwa [r,s]⟩
  · rintro ⟨n,m,t,a,h⟩
    exact ⟨(List.range n).map (fun i => t (0+i)),by simpa using a,
      (List.range m).map (fun i => t (n+k+i)),by simpa [List.map_map,Function.comp_def,segment] using h⟩

theorem surround (F : ℕ → A) (f : G → A) (t : ℕ → G) (n k l : ℕ) (b : n+k ≤ l)
    (left : ∀ i < n, F i = f (t i)) (right : ∀ i, n+k ≤ i → F i = f (t i)) :
    (List.range l).map F = segment f t 0 n ++ (List.range k).map (fun i => F (n+i)) ++
      segment f t (n+k) (l-(n+k)) := by
  have h : l = n+k+(l-(n+k)) := (Nat.add_sub_of_le b).symm
  conv => lhs; rw [h,List.range_add,List.range_add (n := n) (m := k)]
  simp only [List.map_append,List.map_map,Function.comp_def,segment,Nat.zero_add]
  have a : (List.range n).map F = (List.range n).map (fun i => f (t i)) :=
    List.map_congr_left (fun _ l => left _ (List.mem_range.mp l))
  rw [a]
  congr 1
  exact List.map_congr_left (fun i _ => right (n+k+i) (by omega))

def cellWord (c : Config Q G) (l : ℕ) : Text Q G :=
  (List.range l).map (fun i => .inl (cellAt c i))

def plainCell (Q : Type) (a : G) : Glyph Q G := .inl (a,none)
def headCell (q : Q) (a : G) : Glyph Q G := .inl (a,some q)

theorem cell_word_split (c : Config Q G) (l : ℕ) (p : c.head < l) :
    cellWord c l = segment (plainCell Q) c.tape 0 c.head ++
      [headCell c.control (c.tape c.head)] ++
      segment (plainCell Q) c.tape (c.head+1) (l-(c.head+1)) := by
  unfold cellWord
  rw [surround _ (plainCell Q) c.tape c.head 1 l p]
  · simp [List.range_succ,cellAt,headCell]
  · intro i h
    simp [cellAt,plainCell,h.ne]
  · intro i h
    simp [cellAt,plainCell,show i ≠ c.head by omega]

theorem build_cells [Fintype Q] [Fintype G] :
    Builds (fun P => ∃ (c : Config Q G), ∃ l, c.head < l ∧ P (cellWord c l)) := by
  have u := fun q : Q => build_union (fun a : G =>
    build_sides a (plainCell Q) 1 [headCell q a] true)
  apply build_eq (build_union u)
  intro P
  constructor
  · rintro ⟨q,a,n,m,t,_,h⟩
    let c : Config Q G := ⟨q,n,fun i => if i = n then a else t i⟩
    refine ⟨c,n+1+m,show n < n+1+m by omega,?_⟩
    rw [cell_word_split _ _ (show n < n+1+m by omega)]
    have left : segment (plainCell Q) c.tape 0 n = segment (plainCell Q) t 0 n := by
      apply List.map_congr_left
      intro i l
      simp [c,(List.mem_range.mp l).ne]
    have right : segment (plainCell Q) c.tape (n+1) m = segment (plainCell Q) t (n+1) m := by
      apply List.map_congr_left
      intro i _
      simp [c,show n+1+i ≠ n by omega]
    change P (segment (plainCell Q) c.tape 0 n ++ [headCell q (c.tape n)] ++
      segment (plainCell Q) c.tape (n+1) (n+1+m-(n+1)))
    rw [left,Nat.add_sub_cancel_left,right,show c.tape n = a by simp [c]]
    exact h
  · rintro ⟨c,l,p,h⟩
    rw [cell_word_split c l p] at h
    exact ⟨c.control,c.tape c.head,c.head,l-(c.head+1),c.tape,Or.inl rfl,h⟩

end Index
