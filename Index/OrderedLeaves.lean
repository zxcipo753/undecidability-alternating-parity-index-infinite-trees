module
public import Index.OrderedWords
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
open Effective
variable [Fintype Q] [Fintype A] [Fintype Z]
variable {M : MachineRule Q A} {s : Config Q A} {k : ℕ}

theorem raw_leaves (J K : Band) (B : Reader (Glyph Q A) Z)
    (inv : Invariant Vertex (Beginnings s k) Errors (Edge M) (Reads B)) :
    ∃ (T : Bool → Type) (_ : ∀ i, Fintype (T i)) (H : ∀ i, Test J (Ink K (Glyph Q A)) (T i))
      (q : ∀ i, T i) (b : ∀ i, SerialProof.Mode J (T i)),
      (∀ i, OrderedTest below (H i)) ∧ ∀ (X : Type) (e : Edges X), FullEdges e → ∀ l,
      LeafRule H q b e l False (wide K Q A) (fun _ => False) (fun _ => False) ∧
      LeafRule H q b e l True (Readable K M) (loaded_startInk K s k) (endInk K Q A) := by
  choose Y f C start inc spec using bit_scan B
  let H := fun i => pull (wordScan J (C i)) (takeSet (K := K))
  refine ⟨_,fun i => by let _ := f i; exact inferInstanceAs (Fintype (Y i → Prop)),H,start,
    fun i _ => i,fun i => scan_order (inc i),fun X e m l => ?_⟩
  have scan (x) (h : ∀ t, Resolution e x t → wide K Q A (l ∘ t)) :
      (∃ d, wordPath e l x d) ∧
      (∀ i, Win (mixed e l (H i) (fun _ => i)) true (x,start i) ↔
        gather i (wordPath e l x) (fun d => bit (Reads B) d i)) ∧
      ∀ d, wordPath e l x d → Enlarged d := by
    have v (t) (r : Resolution e x t) : ∃ d, printWord K d = l ∘ t := by
      obtain ⟨d,_,w⟩ := h _ r
      exact ⟨d,w⟩
    have stop := paths_end m v
    obtain ⟨t,r⟩ := pick_tree m x
    obtain ⟨d,u⟩ := v t r
    refine ⟨⟨d,read_path r u⟩,fun i => ?_,fun d p => ?_⟩
    · rw [← spec i]
      change Win (choiceGame i e (takeSet ∘ l) (wordScan J (C i))) true (x,start i) ↔ _
      rw [SerialProof.scan_exact]
      cases i
      · exact (pass_iff.trans (and_iff_right stop))
      · exact pass_some
    · obtain ⟨z,r',w⟩ := path_real m p
      obtain ⟨d',t',u'⟩ := h _ r'
      exact w _ u' ▸ t'
  constructor
  · intro x h
    obtain ⟨ne,v,g⟩ := scan x h
    have good (d) (p : wordPath e l x d) :
        FitsAnswer False (bit (Reads B) d) (fun _ => True) := by
      obtain ⟨i,z⟩ := bit_exists (Reads B) (g d p)
      exact ⟨i,z,fun k => k.elim,trivial⟩
    refine answer_map (gather_answer (Y := bit (Reads B)) (R := fun _ _ => True) ne good) v ?_
    rintro i ⟨d,p,_⟩
    obtain ⟨t,r,_⟩ := path_real m p
    exact ⟨t,r,h t r,fun k => k.elim,fun k => k.elim⟩
  · intro x h
    obtain ⟨ne,v,g⟩ := scan x (fun t r => readable_wide K M _ (h t r))
    have good (d) (p : wordPath e l x d) :
        FitsAnswer True (bit (Reads B) d) (bit (Reads B) d) := by
      obtain ⟨i,z⟩ := bit_exists (Reads B) (g d p)
      obtain ⟨t,r,w⟩ := path_real m p
      obtain ⟨b,o,c⟩ := h t r
      obtain rfl := w b c
      exact ⟨i,z,fun _ _ a => loaded_bit_agreement inv o a z,z⟩
    refine answer_map (gather_answer (Y := bit (Reads B)) (R := bit (Reads B)) ne good) v ?_
    rintro i ⟨d,p,u⟩
    obtain ⟨t,r,w⟩ := path_real m p
    have k := loaded_bit_allowed inv u
    exact ⟨t,r,h t r,fun ⟨b,v,c⟩ => k.1 (w b c ▸ v),fun ⟨b,v,c⟩ => k.2 (w b c ▸ v)⟩

end OrderedGraph
end Index
