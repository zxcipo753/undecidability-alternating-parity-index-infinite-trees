module
public import Index.RawSound
public import Index.BoxValues
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

theorem path_exists [Listable A] (m : FullEdges e)
    (h : ∀ t, Resolution e x t → ∃ d : Display A, WordView (l ∘ t) d) (o : List I) :
    ∃ d, TapePath e l o x d := by
  apply word_induction m h (fun z => ∃ d, TapePath e l o z d)
  · exact fun y a => ⟨_,.stop a⟩
  · intro y a ih
    obtain ⟨u,k⟩ := m y false
    obtain ⟨d,r⟩ := ih u k
    obtain ⟨p,g⟩ := packet_some m l o y
    exact ⟨_,.more a g k r⟩

variable [Fintype Q] [Fintype A] [Fintype Z]

theorem bit_scan (B : Reader (Glyph Q A) Z) (i : Bool) :
    ∃ (Y : Type) (_ : Fintype Y) (C : Scan (Slots (Glyph Q A)) Y) (s : Y → Prop),
      upward C ∧ finish C s = fun d => bit (Reads B) d i := by
  have v : WordRegular (Vertex (Q := Q) (G := A)) :=
    language_of (build_vertex Q A) (by simp)
  obtain ⟨S,f,T,e⟩ := v
  let R : Reader (Glyph Q A) (S × Z) := ⟨(T.start,B.start),
    fun z a => (T.next z.1 a,B.next z.2 a),fun z => T.final z.1 ∧ (B.final z.2 ↔ i = true)⟩
  have both : ∀ (x : Text Q A) z, x.foldl R.next z =
      (x.foldl T.next z.1,x.foldl B.next z.2) := by
    intro x
    induction x with
    | nil => exact fun _ => rfl
    | cons a x ih => exact fun z => ih _
  have eq : ∀ x, Reads R x ↔ Vertex x ∧ (Reads B x ↔ i = true) := by
    intro x
    rw [← e]
    unfold Reads
    rw [both]
  refine ⟨_,inferInstance,guesses R,beginAt R,?_,?_⟩
  · rintro s t h q y ⟨g,a,w⟩
    exact ⟨g,h _ a,w⟩
  · funext d
    apply propext
    rw [guessed_exact]
    exact exists_congr fun x => by rw [eq,and_assoc,and_left_comm]; tauto

open Effective
variable [Listable Q] [Listable A]
variable {M : MachineRule Q A} {s : Config Q A} {k : ℕ}

theorem raw_leaves (J : Band) (B : Reader (Glyph Q A) Z)
    (inv : Invariant Vertex (Beginnings s k) Errors (Edge M) (Reads B)) :
    ∃ (T : Bool → Type) (_ : ∀ i, Fintype (T i)) (H : ∀ i, Machine J (T i))
      (q : ∀ i, T i) (b : ∀ i, Mode J (T i)),
      ∀ (X : Type) (e : Edges X), FullEdges e → ∀ l,
      LeafRule H q b e l False (Compile.enlargedLeaf J M) (fun _ => False) (fun _ => False) ∧
      LeafRule H q b e l True (Compile.Domain J M) (SeedPos J s k) (Compile.Negatives J M) := by
  choose Y f C start inc spec using bit_scan B
  let o := places (Sym (Glyph Q A))
  let H := fun i => rawScan J o (C i)
  let q := fun i => (Sum.inl (start i) : ScanState o (Y i))
  refine ⟨_,fun i => by let _ := f i; exact inferInstanceAs (Fintype (ScanState o (Y i))),H,q,fun i => rawMode i o,fun X e m l => ?_⟩
  have scan (x) (h : ∀ t, Resolution e x t → Compile.enlargedLeaf J M (l ∘ t)) :
      (∃ d, TapePath e l o x d) ∧
      (∀ i, Win (mixed e l (H i) (rawMode i o)) true (x,q i) ↔
        gather i (TapePath e l o x) (fun d => bit (Reads B) d i)) ∧
      ∀ d, TapePath e l o x d → Enlarged d := by
    have v (t) (r : Resolution e x t) : ∃ d : Word Q A, WordView (l ∘ t) d := by
      obtain ⟨d,w,_⟩ := enlarged_view (h _ r)
      exact ⟨d,w⟩
    refine ⟨path_exists m v o,fun i => ?_,fun d p => ?_⟩
    · rw [← spec i]
      exact raw_scan_exact m v i o (C i) (inc i) (start i)
    · obtain ⟨t,r,w⟩ := tape_real m p
      obtain ⟨d',w',u⟩ := enlarged_view (h _ r)
      exact view_unique w' w ▸ u
  constructor
  · intro x h
    obtain ⟨ne,v,g⟩ := scan x h
    have good (d) (p : TapePath e l o x d) :
        FitsAnswer False (bit (Reads B) d) (fun _ => True) := by
      obtain ⟨i,z⟩ := bit_exists (Reads B) (g d p)
      exact ⟨i,z,fun k => k.elim,trivial⟩
    refine answer_map (gather_answer (Y := bit (Reads B)) (R := fun _ _ => True) ne good) v ?_
    rintro i ⟨d,p,_⟩
    obtain ⟨t,r,_⟩ := tape_real m p
    exact ⟨t,r,h t r,fun k => k.elim,fun k => k.elim⟩
  · intro x h
    obtain ⟨ne,v,g⟩ := scan x (fun t r => Compile.enlarged_sub J M _ (h t r))
    have good (d) (p : TapePath e l o x d) :
        FitsAnswer True (bit (Reads B) d) (bit (Reads B) d) := by
      obtain ⟨i,z⟩ := bit_exists (Reads B) (g d p)
      obtain ⟨t,r,w⟩ := tape_real m p
      exact ⟨i,z,fun _ _ a => loaded_bit_agreement inv (original_view w (h t r)) a z,z⟩
    refine answer_map (gather_answer (Y := bit (Reads B)) (R := bit (Reads B)) ne good) v ?_
    rintro i ⟨d,p,u⟩
    obtain ⟨t,r,w⟩ := tape_real m p
    have k := loaded_bit_allowed inv u
    exact ⟨t,r,h t r,fun a => k.1 (shown_view w a),fun a => k.2 (shown_view w a)⟩

end SerialProof
end Index
