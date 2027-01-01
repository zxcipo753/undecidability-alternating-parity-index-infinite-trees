module
public import Index.OuterCompile
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable {I D : Type} {κ : I → X} {ac : A → ℕ} {L : I → Tree A → Prop}

noncomputable def relabelD [Fintype D] [Fintype A] (d : Device X) (dc : D → ℕ)
    (ac : A → ℕ) (R : D → A → Prop) : Device X where
  states := d.states
  start := d.start
  step x q b p := decide (∃ z a, dc z = b ∧ R z a ∧ d.step x q (ac a) p = true)
  enum := d.enum
  init := d.init
  computeStep := by
    intro Y _ x q b p hx hq hb hp
    apply PrimrecPred.decide
    apply fin_ex
    intro z
    apply fin_ex
    intro a
    exact PrimrecPred.and (Primrec.eq.comp (.const _) hb)
      (PrimrecPred.and (Primrec.primrecPred (.const _))
        (Primrec.eq.comp (d.computeStep hx hq (.const _) hp) (.const _)))

def relabel (R : D → A → Prop) (B : Test J A Q) : Test J D Q :=
  ⟨fun q z P => ∃ a, R z a ∧ B.delta q a P,
    fun _ _ _ _ m ⟨a,r,v⟩ => ⟨a,r,B.mono _ _ _ _ m v⟩⟩

theorem relabel_exact [Fintype D] [Fintype A] {d : Device X} {x : X}
    {B : Test J A Q} {e : Q → ℕ} {q : Q} {dc : D → ℕ} (hd : Function.Injective dc)
    (R : D → A → Prop) (h : Implements d x ac B q e) :
    Implements (relabelD d dc ac R) x dc (relabel R B) q e := by
  refine ⟨h.injective,h.mem,h.init,?_⟩
  intro r s p
  simp only [relabelD,decide_eq_true_eq,hd.eq_iff,h.delta,relabel,exists_and_left,exists_eq_left]

theorem Family.binary [Fintype A] (al : Listing A) (a : A)
    (h : Family κ (letterId al) J L) :
    Family κ (letterId listBool) J (fun i t => L i (unpackWord al a t)) := by
  let K := fun z t => pick al a t al.states = z
  let R := fun (z : Signals Bool A) y => z.2 y
  let m := mix (letterId listBool) (letterId al) al
  have k (j : A) : Family κ (letterId listBool) J (fun _ => K j) :=
    fixed_family κ (letter_inj _) (fixed_language (pickCode _ _ _ _ _))
  obtain ⟨f,v⟩ := branches (R := fun _ => K) al k
  obtain ⟨d,w⟩ := h
  refine ⟨wire (fun _ => alphabet al) (.const _) (relabelD d m (letterId al) R) f,fun i => ?_⟩
  obtain ⟨S,B,q,e,g,ok⟩ := w i
  have pos : MonotoneInput (relabel R B) :=
    fun _ _ _ _ _ le ⟨z,b,t⟩ => ⟨z,le _ b,t⟩
  apply (wire_exact (hl := Primrec.const (α := X) (alphabet al)) (letter_inj al) rfl pos
    (relabel_exact (mix_inj (letter_inj listBool) (letter_inj al) al) R g) (v i)).congr
  intro t
  dsimp only
  rw [← ok]
  apply embed (run_bound B _) id Function.injective_id _ ([],q)
  intro z P
  constructor
  · exact fun b => ⟨_,rfl,b⟩
  · rintro ⟨y,l,p⟩
    change unpackWord al a t z.1 = y at l
    subst y
    exact p

theorem Family.left {N : I → Tree Bool → Prop} (h : Family κ (letterId listBool) J N) :
    Family κ (letterId listBool) J (fun i t => N i (subtree t [false])) := by
  obtain ⟨d,w⟩ := h
  exact ⟨pathD d (fun _ => 0) (.const _),fun i => path_exact (w i)⟩

theorem Family.tagged {N : I → Tree Bool → Prop} {P : Tree Bool → Prop}
    (h : Family κ (letterId listBool) J N) (p : Recognizes J P) :
    Family κ (letterId listBool) J (fun i => tag (N i) P) := by
  have test (b : Bool) := fixed_family κ (letter_inj listBool) (root_letter J (· = b))
  have k := fixed_family κ (letter_inj listBool) p
  apply (((test true).meet k.left).join ((test false).meet h.left)).congr
  intro i t
  cases e : t [] <;> simp [tag,e]

noncomputable def targetLang (c : Instance J) := binaryUnion (U c) (views (boards J) c.v)

theorem target_ready (width : 3 ≤ J.width) :
    Family data (letterId listBool) (larger J) (targetLang (J := J)) := by
  obtain ⟨f,w⟩ := hidden_wired J
  have h := (outer_ready width (letter_inj _) id w).binary (boards J) (pad J)
  exact h.tagged (fixed_language (binaryTable (boards J) (pad J)
    (embedTable (firstSpan J) (fixedGame J))))

theorem target_spec (width : 3 ≤ J.width) (c : Instance J) :
    (Recognizes J (targetLang c) ↔ yes c) ∧ ¬ Recognizes (up J) (targetLang c) ∧
    Recognizes (larger (up J)) (targetLang c) := by
  let u := sized (asPresentation (boards J) c.u) c.band
  have k := binary_union_exact width u (views (boards J) c.v) c.sub c.dis
  exact ⟨k.1,k.2,fixed_language (unionTable width (secondSpan J) u (views (boards J) c.v) c.dis)⟩

end Uniform
end Effective
end Index
