module
public import Index.LayerAtoms
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
open Effective Effective.Uniform Compile
set_option maxHeartbeats 1800000
variable {J : Band} {A I Q V : Type} {S : I → Type}

variable {L H : Tree A → Prop}

theorem layers_leaf (h : Recognizes J L) : Layers J L := by
  refine ⟨Unit,inferInstance,fun _ => L,_,fun _ => h,
    root_letter (up J) (fun z : Signals A Unit => z.2 ()),fun t => ?_⟩
  change L (subtree t []) ↔ L t
  rw [show subtree t [] = t from funext fun v => by simp [subtree]]

theorem layers_pair (h : Layers J L) (k : Layers J H) :
    Layers J (fun t => L t ∧ H t) ∧ Layers J (fun t => L t ∨ H t) := by
  obtain ⟨Y,f,F,P,r,a,s⟩ := h
  obtain ⟨Z,g,G,M,o,b,u⟩ := k
  let K : Y ⊕ Z → Tree A → Prop := Sum.elim F G
  have m : ∀ i, Recognizes J (K i) := by
    rintro (i|i)
    · exact r _
    · exact o _
  have y := precompose a (fun z : Signals A (Y ⊕ Z) => (z.1,z.2 ∘ Sum.inl))
  have w := precompose b (fun z : Signals A (Y ⊕ Z) => (z.1,z.2 ∘ Sum.inr))
  exact ⟨⟨Y ⊕ Z,inferInstance,K,_,m,inter y w,fun t => and_congr (s t) (u t)⟩,
    ⟨Y ⊕ Z,inferInstance,K,_,m,union_test y w,fun t => or_congr (s t) (u t)⟩⟩

theorem layers_child (h : Layers J L) (d : Bool) : Layers J (fun t => L (subtree t [d])) := by
  obtain ⟨Y,f,F,P,r,a,s⟩ := h
  refine ⟨Y,f,F,_,r,Index.descend a d,fun t => ?_⟩
  have eq : subtree (observe F t) [d] = observe F (subtree t [d]) := by
    funext u
    apply Prod.ext
    · rfl
    have z : subtree (subtree t [d]) u = subtree t (u ++ [d]) := by
      funext v; simp [subtree,List.append_assoc]
    change (fun i => F i (subtree t (u ++ [d]))) = fun i => F i (subtree (subtree t [d]) u)
    rw [z]
  rw [eq]
  exact s _

theorem layers_tag {P M : Tree Bool → Prop} (h : Layers J P) (k : Recognizes J M) :
    Layers J (tag P M) := by
  have test (b : Bool) := layers_leaf (root_letter J (fun a : Bool => a = b))
  have r := (layers_pair (test true) (layers_child (layers_leaf k) false)).1
  have l := (layers_pair (test false) (layers_child h false)).1
  have e : tag P M = _ := show tag P M = fun t =>
      (t [] = true ∧ M (subtree t [false])) ∨ (t [] = false ∧ P (subtree t [false])) by
    funext t
    cases a : t [] <;> simp [tag,a]
  rw [e]
  exact (layers_pair r l).2

def liftBits (s : Listing A) (a : A) (t : Tree (Signals Bool I)) : Tree (Signals A I) :=
  fun u => (unpackWord s a (Prod.fst ∘ t) u,(t (slot u)).2)

theorem read_bits (s : Listing A) (a : A) {P : Tree (Signals A I) → Prop}
    (h : Recognizes J P) : Recognizes J (fun t => P (liftBits s a t)) := by
  let _ := enumerated s
  obtain ⟨U,f,B,q,e⟩ := h
  let D : Test J (Signals (Signals Bool I) A) U := {
    delta := fun z l M => ∃ y, l.2 y ∧ B.delta z (y,l.1.2) M
    mono := fun _ _ _ _ m ⟨y,j,b⟩ => ⟨y,j,B.mono _ _ _ _ m b⟩ }
  have m : Index.MonotoneInput D := fun _ _ _ _ _ k ⟨y,l,p⟩ => ⟨y,k _ l,p⟩
  have w (y : A) := precompose (fixed_language (pickCode J s a y s.states))
    (Prod.fst : Signals Bool I → Bool)
  apply iff_language (compile_queries m q w)
  intro t
  rw [← e]
  apply embed (run_bound B _) id Function.injective_id _ ([],q)
  intro x V
  constructor
  · exact fun p => ⟨_,rfl,p⟩
  · rintro ⟨y,l,p⟩
    change unpackWord s a (Prod.fst ∘ t) x.1 = y at l
    subst y
    exact p

theorem layers_binary (s : Listing A) (a : A) (h : Layers J L) :
    Layers J (fun t => L (unpackWord s a t)) := by
  obtain ⟨Y,f,F,P,r,b,w⟩ := h
  let K := fun i t => F i (unpackWord s a t)
  have k (i : Y) : Recognizes J (K i) := (binary_exact s a _ _).mpr (r i)
  refine ⟨Y,f,K,_,k,read_bits s a b,fun t => ?_⟩
  have eq : liftBits s a (observe K t) = observe F (unpackWord s a t) := by
    funext u
    apply Prod.ext
    · rfl
    have z : unpackWord s a (subtree t (slot u)) = subtree (unpackWord s a t) u := by
      funext v
      simp only [unpackWord,subtree,slot_append]
      congr 1
      funext w
      simp [subtree,List.append_assoc]
    change (fun i => F i (unpackWord s a (subtree t (slot u)))) = _
    rw [z]
    rfl
  rw [eq]
  exact w _

end SyntaxCode
end Index
