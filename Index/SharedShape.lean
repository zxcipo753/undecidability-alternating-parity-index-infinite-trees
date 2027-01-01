module
public import Index.HardPartition
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {G : Type} [Listable G] {J : Band}

def blocks (J : Band) (G : Type) [Listable G] (n : ℕ) (g : ℕ → Sym G → Board J) :=
  (List.range n).foldr (fun i t => joinAt (pad J) t (hub (pad J) (g i) (places (Sym G))))
    (fun _ => (false,base J))

theorem spine_blocks {z : List (Sym G)} {t : Board J} (p : Compile.Spine J z t) :
    ∃ g : ℕ → Sym G → Board J, t = blocks J G z.length g ∧
      ∀ i (h : i < z.length) a, W (g i a) ↔ orderSym a z[i] := by
  induction p with
  | stop => exact ⟨fun _ _ => fun _ => pad J,rfl,fun _ h => by simp at h⟩
  | @cons z zs t g e p ih =>
    obtain ⟨f,rfl,u⟩ := ih
    refine ⟨fun i => match i with | 0 => g | k+1 => f k,?_,?_⟩
    · simp only [blocks,List.length_cons,List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
    · rintro (_|i) h a
      · exact e _
      · exact u i (by simpa using h) _

theorem equal_shape {x y : List (Sym G)} {s t : Board J} (a : Compile.Spine J x s)
    (b : Compile.Spine J y t) (e : x.length = y.length) :
    ∃ g h, s = blocks J G x.length g ∧ t = blocks J G x.length h := by
  obtain ⟨g,p,_⟩ := spine_blocks a
  obtain ⟨h,q,_⟩ := spine_blocks b
  exact ⟨g,h,p,by rw [e]; exact q⟩

end Effective
end Index
