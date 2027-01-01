module
public import Index.InputWords
public import Index.PrefixCodes
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {Q G : Type} [Listable Q] [Listable G] [Inhabited G]

def rowLang (J : Band) (M : MachineRule Q (Sheet G)) (a b c : G) (i : Bool) (n : ℕ) :=
  PrefixLang J (tagWord i (opening M a b) ++ List.replicate n (.inl (i,cell Q c)))
    (TaggedTail (cell Q (default : G)) i)

theorem rows (J : Band) (M : MachineRule Q (Sheet G)) (a b c : G) (n : ℕ) :
    SeedPos J (loaded M (a :: b :: List.replicate n c)) (n+2) =
      fun t => rowLang J M a b c false n t ∨ rowLang J M a b c true n t := by
  funext t
  apply propext
  suffices SeedPos J (loaded M (a :: b :: List.replicate n c)) (n+2) t ↔
      ∃ i, rowLang J M a b c i n t from
    this.trans ⟨fun ⟨i,h⟩ => by cases i; exact .inl h; exact .inr h,
      fun h => h.elim (fun v => ⟨false,v⟩) (fun v => ⟨true,v⟩)⟩
  constructor
  · rintro ⟨_,⟨i,x,h,rfl⟩,p⟩
    obtain ⟨y,u,rfl⟩ := (initial_iff _ _ _ _ _ _).mp h
    exact ⟨i,_,⟨y,u,rfl⟩,by simpa only [tagWord,List.map_append,List.map_replicate] using p⟩
  · rintro ⟨i,_,⟨y,u,rfl⟩,p⟩
    exact ⟨_,⟨i,_,(initial_iff _ _ _ _ _ _).mpr ⟨y,u,rfl⟩,rfl⟩,
      by simpa only [tagWord,List.map_append,List.map_replicate] using p⟩

theorem seed_code (J : Band) (M : MachineRule Q (Sheet G)) (a b c : G) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n,
      boardLang J (f n) = SeedPos J (loaded M (a :: b :: List.replicate n c)) (n+2) := by
  have h : ∀ i, ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, boardLang J (f n) = rowLang J M a b c i n :=
    fun i => prefix_code J _ _ _ (tail_tags _ i)
  obtain ⟨f,u,r⟩ := h false
  obtain ⟨g,v,s⟩ := h true
  obtain ⟨w,d,e⟩ := union_code J
  refine ⟨_,d.comp (u.pair v),fun n => ?_⟩
  simp only [e,r,s,rows]

end Effective
end Index
