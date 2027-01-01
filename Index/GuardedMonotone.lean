module
public import Index.GuardedTrees
@[expose] public section
namespace Index
namespace Branching
open scoped Classical
variable {A B X : Type} {J K : Band}
set_option maxHeartbeats 400000

theorem same_edges (M N : Frame Unit Bool X) (e : M.edge = N.edge) :
    (decodeFrame directionTags M).edge = (decodeFrame directionTags N).edge := by
  funext d x y
  have f := fixed_local M N e (incoming directionTags d) (incoming_constant _ _ _).1 y
  simp only [decodeFrame,e,f]

theorem region_up (M N : Frame Unit Bool X) (e : M.edge = N.edge)
    (x : X) (h : region directionTags M x) : region directionTags N x := by
  have serialEq : serialBody (decodeFrame directionTags M) = serialBody (decodeFrame directionTags N) := by
    apply OrderHom.ext
    funext u
    simp only [serialBody,OrderHom.coe_mk,same_edges M N e]
    rfl
  refine ⟨?_,(fixed_local _ _ e _ (live_constant _ _).1 x).mp h.2.1,serialEq ▸ h.2.2⟩
  let p := markerGuard (⟨0,2,le_rfl⟩ : Band) directionTags.tags.length (B := Bool)
  have pos : p.positive (fun _ _ => True) :=
    ⟨local_positive _ _ (live_constant _ _).2,local_positive _ _ (live_constant _ _).2,trivial⟩
  have m := positive_interp _ M N e (fun _ => trivial) p pos Empty.elim
  simp only [p,mark_formula] at m
  exact m _ h.1

theorem bit_read (M : Frame Unit Bool X) (f : Addr → X)
    (e : ∀ i d y, (decodeFrame directionTags M).edge d (f i) y ↔ y = f (d::i))
    (p : Modal J Bool Empty) :
    interp (decodeFrame directionTags M) (bitForm p) Empty.elim (f []) ↔
    meaning (M.label ∘ f) p Empty.elim [] := by
  rw [tree_read _ _ e]
  change interp (bitSystem (M.label ∘ f)).frame _ _ _ ↔ _
  rw [bit_form_exact]

theorem marked_monotone (fin : Bool) (p : Modal J Bool Empty)
    {H : Tree Bool → Prop} (a : ∀ t, meaning t p Empty.elim [] ↔ H t) (inc : UpwardBits H) :
    FrameIncreasing true fin (marked p) := by
  intro Y M N c e rise x
  unfold marked
  rw [guarded_exact,guarded_exact]
  rintro ⟨reg,w⟩
  refine ⟨region_up M N e x reg,?_⟩
  obtain ⟨f,r,k⟩ := unfold_region directionTags M (c.1 rfl) reg
  have l : ∀ i d y, (decodeFrame directionTags N).edge d (f i) y ↔ y = f (d::i) :=
    same_edges M N e ▸ k
  rw [← r,bit_read _ f k,a] at w
  rw [← r,bit_read _ f l,a]
  exact inc _ _ (fun i => (show ∀ x y : Bool, x ≤ y → x = true → y = true by decide)
    _ _ (rise (f i))) w

end Branching
end Index
