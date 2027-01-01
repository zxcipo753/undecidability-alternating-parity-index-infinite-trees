module
public import Index.LoadedPromise
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {Q G : Type}

def Suffix (u : Glyph Q G) (x : Text Q G) :=
  ∃ k a b, 0 < a ∧ 0 < b ∧ x = List.replicate k u ++ [separatorGlyph] ++
    List.replicate a (digit false) ++ [separatorGlyph] ++ List.replicate b (digit false)

def tail_plan (u : Glyph Q G) : Plan (fun P => ∃ x, Suffix u x ∧ P x) := by
  apply plan_eq (plan_cat (plan_cat (plan_cat (plan_cat (plan_rep u)
    (plan_one separatorGlyph)) (plan_plus (digit false))) (plan_one separatorGlyph))
    (plan_plus (digit false)))
  intro P
  exact ⟨fun ⟨k,a,h,b,g,e⟩ => ⟨_,⟨k,a,b,h,g,rfl⟩,e⟩,
    fun ⟨_,⟨k,a,b,h,g,rfl⟩,e⟩ => ⟨k,a,h,b,g,e⟩⟩

def TaggedTail (u : Glyph Q G) (i : Bool) (z : List (Sym (Glyph Q G))) :=
  ∃ x, Suffix u x ∧ z = tagWord i x

def tail_tags (u : Glyph Q G) (i : Bool) : Plan (fun P => ∃ z, TaggedTail u i z ∧ P z) := by
  apply plan_eq (plan_map (tail_plan u) (fun a => (Sum.inl (i,a) : Sym (Glyph Q G))))
  intro P
  exact ⟨fun ⟨x,a,h⟩ => ⟨_,⟨x,a,rfl⟩,h⟩,fun ⟨_,⟨x,a,rfl⟩,h⟩ => ⟨x,a,h⟩⟩

variable [Inhabited G]

def cell (Q : Type) (a : G) : Glyph Q (Sheet G) := .inl ((false,a,default),none)

def opening (M : MachineRule Q (Sheet G)) (a b : G) : Text Q (Sheet G) :=
  [modeGlyph false,.inl ((true,a,default),some M.initial),cell Q b]

theorem cell_list (Q : Type) (c : G) (n k : ℕ) :
    (List.range (n+k)).map (fun i => cell Q ((List.replicate n c).getI i)) =
      List.replicate n (cell Q c) ++ List.replicate k (cell Q (default : G)) := by
  rw [List.range_add,List.map_append,List.map_map]
  have eq : (List.range n).map (fun i => cell Q ((List.replicate n c).getI i)) =
      (List.range n).map (fun _ => cell Q c) := by
    apply List.map_congr_left
    intro i h
    simp [List.getI_eq_getElem?_getD,List.mem_range.mp h]
  rw [eq]
  simp [Function.comp_def,List.getI_eq_getElem?_getD,List.getElem?_replicate]

theorem loaded_field (M : MachineRule Q (Sheet G)) (a b c : G) (n k : ℕ) :
    firstField (loaded M (a :: b :: List.replicate n c)) (n+k+2) false =
      opening M a b ++ List.replicate n (cell Q c) ++
        List.replicate k (cell Q (default : G)) ++ [separatorGlyph] := by
  rw [List.append_assoc (opening M a b),← cell_list]
  simp only [firstField,loaded,beginSheet,opening,modeGlyph,List.range_succ_eq_map,
    List.map_cons,List.map_map,Function.comp_def,origin,Nat.succ_ne_zero,
    decide_false,decide_true,ite_false,ite_true,List.getI_eq_getElem?_getD,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,cell,
    List.cons_append,List.nil_append]

theorem initial_iff (M : MachineRule Q (Sheet G)) (a b c : G) (n : ℕ) (x : Text Q (Sheet G)) :
    Beginnings (loaded M (a :: b :: List.replicate n c)) (n+2) x ↔
      ∃ y, Suffix (cell Q (default : G)) y ∧
        x = opening M a b ++ List.replicate n (cell Q c) ++ y := by
  constructor
  · rintro ⟨l,i,j,h,⟨_,p,q⟩,rfl⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨_,⟨k,i,j,by omega,by omega,rfl⟩,?_⟩
    rw [show n+2+k = n+k+2 by omega,plain_parts,loaded_field]
    simp [unary]
  · rintro ⟨_,⟨k,i,j,p,q,rfl⟩,rfl⟩
    refine ⟨n+k+2,i,j,by omega,⟨by change 0 < _; omega,by omega,by omega⟩,?_⟩
    rw [plain_parts,loaded_field]
    simp [unary]

end Effective
end Index
