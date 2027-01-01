module
public import Index.DisplayReader
public import Index.Vertices
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
variable {Q A Y : Type} [Fintype Q] [Fintype A]

theorem displayed_domain (Q A : Type) [Fintype Q] [Fintype A] (J : Band) :
    ∃ L, OrderedLanguage bitInclusion J L ∧ ∀ d : Word Q A, L (showWord d) ↔ Enlarged d := by
  have v : WordRegular (Vertex (Q := Q) (G := A)) :=
    language_of (build_vertex Q A) (by simp)
  obtain ⟨S,f,B,e⟩ := v
  obtain ⟨L,h,r⟩ := ordered_reader J B
  exact ⟨L,h,fun d => (r d).trans (exists_congr fun x => by rw [e,and_comm])⟩

theorem displayed_bits [Fintype Y] (J : Band) (B : Reader (Glyph Q A) Y) (i : Bool) :
    ∃ L, OrderedLanguage bitInclusion J L ∧
      ∀ d : Word Q A, L (showWord d) ↔ bit (Reads B) d i := by
  have v : WordRegular (Vertex (Q := Q) (G := A)) :=
    language_of (build_vertex Q A) (by simp)
  obtain ⟨S,f,T,e⟩ := v
  let R : Reader (Glyph Q A) (S × Y) := ⟨(T.start,B.start),
    fun z a => (T.next z.1 a,B.next z.2 a),fun z => T.final z.1 ∧ (B.final z.2 ↔ i = true)⟩
  have both : ∀ (x : Text Q A) z, x.foldl R.next z =
      (x.foldl T.next z.1,x.foldl B.next z.2) := by
    intro x
    induction x with
    | nil => exact fun _ => rfl
    | cons a x ih => exact fun z => ih _
  obtain ⟨L,h,r⟩ := ordered_reader J R
  refine ⟨L,h,fun d => (r d).trans (exists_congr fun x => ?_)⟩
  have eq : Reads R x ↔ Vertex x ∧ (Reads B x ↔ i = true) := by
    rw [← e]
    unfold Reads
    rw [both]
  rw [eq,and_left_comm]

abbrev LeafTree (Q A : Type) := Tree (Panel (Glyph Q A))

-- A positive partition need only distinguish signs on the original
-- words. On all enlarged words the two tests must cover, and on
-- displayed words outside this domain neither test may succeed.
def LeafCover (J : Band) (M : MachineRule Q A) :=
  ∃ C : Bool → LeafTree Q A → Prop, (∀ i, OrderedLanguage bitInclusion J (C i)) ∧
    (∀ d, Enlarged d ↔ ∃ i, C i (showWord d)) ∧
    (∀ d, Original M d → (C true (showWord d) ↔ ¬ C false (showWord d))) ∧
    (∀ d, Shows (Starts M) d → C true (showWord d)) ∧
    (∀ d, Shows Errors d → C false (showWord d))

theorem display_cover_iff (J : Band) (M : MachineRule Q A) : LeafCover J M ↔ Halts M := by
  rw [invariant_iff]
  constructor
  · rintro ⟨C,h,_,d,s,t⟩
    unfold OrderedLanguage at h
    choose Y fin B q m e using h
    let P := fun z => C true (showWord (principal z))
    have agree : ∀ x y, Legal Vertex (Edge M) x → Legal Vertex (Edge M) y →
        List.Forall₂ orderSym x y → (P x ↔ P y) := by
      intro x y a b r
      have inc : ∀ i, C i (showWord (principal x)) → C i (showWord (principal y)) :=
        fun i p => (e i _).mp (show_mono (m i) r (q i) ((e i _).mpr p))
      exact ⟨inc true,fun p => (d _ ⟨x,a,rfl⟩).mpr
        (fun l => (d _ ⟨y,b,rfl⟩).mp p (inc false l))⟩
    have yes : ∀ z, Tagged (Starts M) z → P z := by
      rintro _ ⟨i,x,v,rfl⟩
      exact s _ ⟨i,x,v,rfl⟩
    have no : ∀ z, Tagged Errors z → ¬ P z := by
      rintro _ ⟨i,x,v,rfl⟩ p
      exact (d _ ⟨_,.inl ⟨i,x,error_vertex x v,rfl⟩,rfl⟩).mp p (t _ ⟨i,x,v,rfl⟩)
    have inv := edges_identify (edge_length M) P agree yes no
    let R := unscan (B true) (q true)
    have eq : Reads R = fun x => P (tagWord false x) :=
      funext fun x => propext ((unscan_exact _ _ _).trans (e true _))
    exact ⟨_,inferInstance,R,eq.symm ▸ inv⟩
  · rintro ⟨Y,f,B,inv⟩
    choose C h e using displayed_bits J B
    refine ⟨C,h,?_,?_,?_,?_⟩
    · intro d
      simp only [e]
      exact ⟨bit_exists _,fun ⟨_,x,v,s,_⟩ => ⟨x,v,s⟩⟩
    · intro d o
      obtain ⟨x,v,u,_⟩ := original_support inv o
      obtain ⟨b,p⟩ := bit_exists (Reads B) (d := d) ⟨x,v,u⟩
      rw [e,e]
      constructor
      · exact fun a z => Bool.false_ne_true (bit_agreement inv o z a)
      · intro n
        cases b
        · exact (n p).elim
        · exact p
    · rintro _ ⟨i,x,v,rfl⟩
      exact (e _ _).mpr ⟨x,start_vertex M x v,(support_principal _ _).mpr
        ((below_tag _ _ _).mpr rfl),iff_of_true (inv.1 x v) rfl⟩
    · rintro _ ⟨i,x,v,rfl⟩
      exact (e _ _).mpr ⟨x,error_vertex x v,(support_principal _ _).mpr
        ((below_tag _ _ _).mpr rfl),iff_of_false (inv.2.1 x v) Bool.false_ne_true⟩

end Cost
end Index
