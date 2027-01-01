module
public import Index.Wire
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable {I : Type} {κ : I → X} {ac : A → ℕ} {L N : I → Tree A → Prop}

def Family (κ : I → X) (ac : A → ℕ) (J : Band) (L : I → Tree A → Prop) :=
  ∃ d : Device X, ∀ i, Computes d (κ i) ac J (L i)

theorem Family.congr (h : Family κ ac J L) (eq : ∀ i t, L i t ↔ N i t) : Family κ ac J N :=
  (funext fun i => funext fun t => propext (eq i t) : L = N) ▸ h

theorem Family.meet (h : Family κ ac J L) (k : Family κ ac J N) :
    Family κ ac J (fun i t => L i t ∧ N i t) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,fun i => (h i).meet (k i)⟩

theorem Family.join (h : Family κ ac J L) (k : Family κ ac J N) :
    Family κ ac J (fun i t => L i t ∨ N i t) := by
  obtain ⟨_,h⟩ := h
  obtain ⟨_,k⟩ := k
  exact ⟨_,fun i => (h i).join (k i)⟩

theorem fixed_family [Fintype A] (κ : I → X) (ha : Function.Injective ac)
    {P : Tree A → Prop} (p : Recognizes J P) : Family κ ac J (fun _ => P) := by
  obtain ⟨d,v⟩ := constant X ha p
  exact ⟨d,fun _ => v _⟩

theorem Family.wider (h : Family κ ac J L) : Family κ ac (larger J) L := by
  obtain ⟨d,v⟩ := h
  refine ⟨d,fun i => ?_⟩
  obtain ⟨S,B,q,e,m,w⟩ := v i
  exact ⟨S,widen B (keep J),q,e,⟨m.injective,m.mem,m.init,m.delta⟩,
    fun t => ((firstSpan J).correct B q t).trans (w t)⟩

def chooseDevice (b : X → Bool) (hb : Primrec b) (d f : Device X) : Device X where
  states x := bif b x then d.states x else f.states x
  start x := bif b x then d.start x else f.start x
  step x q a p := bif b x then d.step x q a p else f.step x q a p
  enum := hb.cond d.enum f.enum
  init := hb.cond d.init f.init
  computeStep := fun x q a p => (hb.comp x).cond (d.computeStep x q a p) (f.computeStep x q a p)

def pullD (d : Device X) (f : Y → X) (h : Primrec f) : Device Y where
  states y := d.states (f y)
  start y := d.start (f y)
  step y := d.step (f y)
  enum := d.enum.comp h
  init := d.init.comp h
  computeStep := fun y => d.computeStep (h.comp y)

theorem choose_compute {d f : Device X} {b : X → Bool} {hb : Primrec b}
    {x : X} {P : Tree A → Prop}
    (v : Computes (if b x then d else f) x ac J P) :
    Computes (chooseDevice b hb d f) x ac J P := by
  cases e : b x <;> simp only [e,Bool.false_eq_true,ite_false,ite_true] at v <;>
    obtain ⟨_,B,q,s,m,h⟩ := v <;> refine ⟨_,B,q,s,⟨m.injective,?_,?_,?_⟩,h⟩ <;>
    simp only [chooseDevice,e,Bool.cond_true,Bool.cond_false]
  all_goals first | exact m.mem | exact m.init | exact m.delta

theorem branches {R : I → H → Tree A → Prop} (hl : Listing H)
    (h : ∀ j, Family κ ac J (fun i => R i j)) :
    ∃ f : Device (X × ℕ), ∀ i j, Computes f (κ i,letterId hl j) ac J (R i j) := by
  unfold Family at h
  choose d v using h
  suffices ∀ l : List H, ∃ f : Device (X × ℕ), ∀ i j, j ∈ l →
      Computes f (κ i,letterId hl j) ac J (R i j) by
    obtain ⟨f,e⟩ := this hl.states
    exact ⟨f,fun i j => e i j (hl.all j)⟩
  intro l
  induction l with
  | nil =>
    exact ⟨⟨fun _ => [],fun _ => 0,fun _ _ _ _ => false,.const _,.const _,
      fun _ _ _ _ => .const _⟩,by simp⟩
  | cons j l ih =>
    obtain ⟨f,k⟩ := ih
    refine ⟨chooseDevice (fun x => decide (x.2 = letterId hl j)) (eqP .snd (.const _))
      (pullD (d j) Prod.fst .fst) f,fun i u e => ?_⟩
    apply choose_compute
    by_cases a : u = j
    · subst u
      simp only [decide_true,ite_true]
      obtain ⟨S,B,q,s,m,z⟩ := v j i
      exact ⟨S,B,q,s,⟨m.injective,m.mem,m.init,m.delta⟩,z⟩
    · simp only [decide_eq_true_eq,(letter_inj hl).eq_iff,a,ite_false]
      exact k i u ((List.mem_cons.mp e).resolve_left a)

theorem fixed_wire [Fintype A] [Fintype Q] {R : I → H → Tree A → Prop}
    (ha : Function.Injective ac) (hl : Listing H) {B : Test J (Signals A H) Q}
    (q : Q) (m : MonotoneInput B) (h : ∀ j, Family κ ac J (fun i => R i j)) :
    Family κ ac J (fun i y => Accept B q (sample (R i) y)) := by
  obtain ⟨f,v⟩ := branches (R := R) hl h
  let _ := enumerated hl
  let a := mix ac (letterId hl) hl
  let s : Listing Q := ⟨Finset.univ.toList,by simp,inferInstance⟩
  let c := letterId s
  let d : Device X := ⟨fun _ => s.states.map c,fun _ => c q,fun _ r b p =>
    decide (∃ i z, c i = r ∧ a z = b ∧ B.delta i z (fun w => p (exitKey c w) = true)),
    .const _,.const _,fun _ hr hb hp => (fixed_step B a c hr hb hp).decide⟩
  refine ⟨wire (fun _ => alphabet hl) (.const _) d f,fun i =>
    wire_exact (letter_inj hl) rfl m (e := c) ⟨letter_inj s,
      fun j => List.mem_map.mpr ⟨_,s.all j,rfl⟩,rfl,?_⟩ (v i)⟩
  intro j t p
  simp only [d,a,c,decide_eq_true_eq,(letter_inj s).eq_iff,
    (mix_inj ha (letter_inj hl) hl).eq_iff,exists_eq_left,exists_and_left]

end Uniform
end Effective
end Index
