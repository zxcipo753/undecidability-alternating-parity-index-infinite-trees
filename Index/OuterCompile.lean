module
public import Index.SideCompile
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable {R : Interface J A} {ac : A → ℕ} {f : Device (RawTriple × ℕ)}

noncomputable def outer (get : A → Letter J) (R : Interface J A) (c : Instance J) (t : Tree A) :=
  exposedGame (J := J) (skeleton (get ∘ t)) (fun u => response R c (subtree t (true::slot u)))

theorem outer_ready [Fintype A] (width : 3 ≤ J.width) (ha : Function.Injective ac)
    (get : A → Letter J) (w : Wired f ac R) :
    Family data ac (larger J) (outer get R) := by
  obtain ⟨bottom,top,queries⟩ := side_ready width w
  let a := evenPair J width
  let s := firstSpan J
  let pn := fun z : Signals A Unit => (get z.1).1 = false → z.2 ()
  let pt := fun z : Signals A Unit => (get z.1).1 = false ∧ z.2 ()
  have mn : MonotoneInput (everywhere J pn) := fun _ _ _ _ _ m h => ⟨fun e => m _ (h.1 e),h.2⟩
  have mt : MonotoneInput (somewhere J pt) := fun _ _ _ _ _ m =>
    Or.imp (fun h => ⟨h.1,m _ h.2⟩) id
  have n := fixed_wire (R := fun c _ t => response R c t ≠ .bottom) ha listUnit () mn
    (fun _ => bottom)
  have t := fixed_wire (R := fun c _ t => response R c t = .top) ha listUnit () mt
    (fun _ => top)
  let view := fun z : Signals A Request => (get z.1,z.2)
  let B := pull (guard a) view
  let D := pull (play s) view
  have mb : MonotoneInput B := fun q x v l P => guard_mono a q (get x) v l P
  have md : MonotoneInput D := fun _ _ _ _ _ m => allow_mono m (fun _ => id)
  have path := fixed_wire (R := askWide R) ha requestList none mb queries
  have game := fixed_wire (R := askWide R) ha requestList () md (fun i => (queries i).wider)
  apply (n.wider.meet (t.wider.join (path.wider.meet game))).congr
  intro c y
  rw [all_exact,some_exact]
  let sides := fun u => localSide R c (subtree y (true::slot u))
  let L := askWide R c
  have dis := c.dis
  let v := decode (U c) (cert c) ∘ sides
  let f := ordinary ∘ v
  let g := skeleton (get ∘ y)
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  change (N ∧ (P ∨ Accept B none (sample L y) ∧ Accept D () (sample L y))) ↔
    (N ∧ (P ∨ F g f))
  refine and_congr_right (fun h => ?_)
  by_cases z : P
  · exact iff_of_true (.inl z) (.inl z)
  simp only [z,false_or]
  have ans : ∀ u, (g u).1 = false → decode (U c) (cert c) (sides u) = .letter (f u) := by
    intro u e
    change v u = .letter (ordinary (v u))
    cases k : v u with
    | bottom => exact False.elim (h u e k)
    | top => exact False.elim (z ⟨u,e,k⟩)
    | letter => rfl
  have good : Valid g f (fun u => adjusted (sample L y u).2) :=
    fun u h => (wide_table dis (ans u h)).1
  refine and_congr (path_test (even_adjacent width) good) ?_
  apply embed (mod_bound g f) (fun u => (u,())) (fun _ _ h => congrArg Prod.fst h) _ []
  intro u Y
  change legal (g u).1 (f u) (fun i => Y (priority g u) (i::u,())) ↔
    allow (g u).1 (answersWide (U c) (cert c) (sides u)) (fun i => Y (color (larger J) (s.high (g u).2)) (i::u,()))
  rw [s.exactColor]
  cases h : (g u).1
  · exact ((wide_table dis (ans u h)).2 _).symm
  · rfl


end Uniform
end Effective
end Index
