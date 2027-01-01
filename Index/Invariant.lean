module
public import Index.Window
@[expose] public section
namespace Index
open scoped Classical
variable {Q G : Type}

def timely (M : MachineRule Q G) (H : ℕ) : Reader (Glyph Q G) (Summary Q G H) where
  start := emptySummary H
  next := observe
  final s := ∃ c l i p, c.head < l ∧ p ≤ i ∧ Within M H c l i ∧
    (window (H+H) c l,meter H true i i p p) = s

theorem timely_exact (M : MachineRule Q G) (H : ℕ) (c : Config Q G) (l i j p q : ℕ)
    (head : c.head < l) (u : p ≤ i) :
    (timely M H).final (window (H+H) c l,meter H true i j p q) ↔
      i = j ∧ p = q ∧ Within M H c l i := by
  constructor
  · rintro ⟨d,k,a,b,z,m,w,e⟩
    obtain ⟨s,t⟩ := within_space w
    simp only [meter,Prod.mk.injEq] at e
    obtain ⟨eq,_,e₁,e₂,e₃,e₄⟩ := e
    have aa := cap_inj t e₁
    have bb := cap_inj t e₂
    have cc := cap_inj (show b < H by omega) e₃
    have dd := cap_inj (show b < H by omega) e₄
    obtain ⟨v,r⟩ := w
    refine ⟨by omega,by omega,v,?_⟩
    rw [← aa,← window_splice eq z s v]
    exact r
  · rintro ⟨rfl,rfl,w⟩
    exact ⟨_,_,_,_,head,u,w,rfl⟩

theorem reads_plain (M : MachineRule Q G) (H : ℕ) (c : Config Q G) (l i a j b : ℕ)
    (head : c.head < l) :
    Reads (timely M H) (plain c l i a j b) ↔ i = j ∧ Within M H c l i := by
  change (timely M H).final ((plain c l i a j b).foldl observe (emptySummary H)) ↔ _
  rw [plain_summary,timely_exact _ _ _ _ _ _ _ _ head (Nat.zero_le _),eq_self,true_and]

theorem reads_testing (M : MachineRule Q G) (H : ℕ) (c : Config Q G) (l i a j b p q : ℕ)
    (head : c.head < l) (u : p ≤ i) (v : q ≤ j) :
    Reads (timely M H) (testing c l i a j b p q) ↔ i = j ∧ p = q ∧ Within M H c l i := by
  change (timely M H).final ((testing c l i a j b p q).foldl observe (emptySummary H)) ↔ _
  rw [testing_summary _ _ _ _ _ _ _ _ _ u v,timely_exact _ _ _ _ _ _ _ _ head u]

theorem timely_forward (M : MachineRule Q G) (H : ℕ) {x y : Text Q G} (h : Forward M x y) :
    Reads (timely M H) x ↔ Reads (timely M H) y := by
  cases h with
  | run c d l i a j b step src dst =>
    rw [reads_plain _ _ _ _ _ _ _ _ src,reads_plain _ _ _ _ _ _ _ _ dst,
      Nat.succ.injEq,within_step step src]
  | enter c l i a j b room =>
    rw [reads_plain _ _ _ _ _ _ _ _ room.1,reads_testing _ _ _ _ _ _ _ _ _ _ room.1
      (Nat.zero_le _) (Nat.zero_le _),eq_self,true_and]
  | tick c l i a j b p q room u v =>
    rw [reads_testing _ _ _ _ _ _ _ _ _ _ room.1 u.le v.le,
      reads_testing _ _ _ _ _ _ _ _ _ _ room.1 u v,Nat.succ.injEq]

theorem halting_invariant (M : MachineRule Q G) (H : ℕ) (stop : computation M H = none) :
    Invariant Vertex (Starts M) Errors (Edge M) (Reads (timely M H)) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨l,a,b,r,rfl⟩
    rw [reads_plain _ _ _ _ _ _ _ _ r.1]
    exact ⟨rfl,within_start M H stop l⟩
  · rintro _ ⟨c,l,i,a,j,b,p,q,r,e,rfl⟩
    rw [reads_testing _ _ _ _ _ _ _ _ _ _ r.1 (by omega) (by omega)]
    rintro ⟨_,_,_⟩
    omega
  · intro x y _ _ e
    exact e.elim (timely_forward M H) (fun a => (timely_forward M H a).symm)

theorem invariant_iff [Fintype Q] [Fintype G] (M : MachineRule Q G) :
    Halts M ↔ ∃ (Y : Type) (_ : Fintype Y) (B : Reader (Glyph Q G) Y),
      Invariant Vertex (Starts M) Errors (Edge M) (Reads B) := by
  constructor
  · rintro ⟨H,h⟩
    exact ⟨_,inferInstance,timely M H,halting_invariant M H h⟩
  · rintro ⟨Y,fin,B,inv⟩
    by_contra n
    exact Nat.lt_irrefl _ (computation_bound B inv (tape_witness n (Fintype.card Y)))

end Index
