module
public import Index.OrderedPresentation
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

variable {D : Type}
theorem carrier (a : I ≃ X) (T : SideTests I (Ink K W) D) (s : X → Line K W D) :
    display (changeCarrier a T) s = display T (s ∘ a) := by
  have e : Bad s ↔ Bad (s ∘ a) := by
    simp only [Bad,Function.comp_apply,a.surjective.exists]
  have b : readAt (changeCarrier a T).base s ↔ readAt T.base (s ∘ a) := by
    constructor
    · exact fun ⟨x,r,h⟩ => ⟨x ∘ a,fun _ => r _,h⟩
    · rintro ⟨x,r,h⟩
      refine ⟨x ∘ a.symm,fun u => ?_,?_⟩
      · simpa using r (a.symm u)
      · simpa [changeCarrier,Function.comp_assoc] using h
  have c : certificates (changeCarrier a T) s ↔ certificates T (s ∘ a) := by
    constructor
    · intro h i
      obtain ⟨x,r,k⟩ := h i
      exact ⟨x ∘ a,fun _ => r _,k⟩
    · intro h i
      obtain ⟨x,r,k⟩ := h i
      refine ⟨x ∘ a.symm,fun u => ?_,?_⟩
      · simpa using r (a.symm u)
      · simpa [changeCarrier,Function.comp_assoc] using k
  have d : mismatch (changeCarrier a T) s = mismatch T (s ∘ a) := by
    funext i
    simp only [mismatch,changeCarrier,Function.comp_apply,a.surjective.exists]
  simp only [display,signals,e,b,c,d]

theorem report_eq {V : Bool → Page K W → Prop} (C : Certificates (Ink K W) D V)
    (U : Page K W → Prop) (s : Bundle K W D) :
    display ⟨U,C.correct,C.letter⟩ s = reply (report C U s) := by
  by_cases b : Bad s
  · have h : fault s := b
    simp [display,b,reply,report,record,honest,evidence,Cost.differs,h]
  have h : ¬fault s := b
  have c : honest C s ↔ certificates ⟨U,C.correct,C.letter⟩ s := by
    constructor
    · intro v i
      obtain ⟨t,m,k⟩ := (v i).resolve_left h
      exact ⟨t,fun y => (m y).1,k⟩
    · intro v i
      obtain ⟨t,m,k⟩ := v i
      exact .inr ⟨t,fun y => ⟨m y,fun _ r => clear_of_good s b _ _ _ _ r (m y)⟩,k⟩
  simp only [display,b,ite_false,report,signals,record,Cost.differs,h,false_or,c]
  rfl

noncomputable def loc (K : Band) (W D : Type) [Fintype W] [Fintype D] (i : Cost.Port K W D) := probePath i Finset.univ.toList

theorem sample_ink [Fintype W] [Fintype D] (t : View K) (u : Addr) :
    serialBits (A := Base K W) (D := D) Finset.univ.toList treeEdges (slot u)
      (Prod.snd ∘ t) ∘ sideIso (slot u) = panel (loc K W D) (subtree t (true::slot u)) := by
  rw [tree_signals]
  funext v i
  cases i <;> rfl

variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Ink K W) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated K W) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Page K W → Prop}


variable [Fintype W] [∀ i, Fintype (S i)]

theorem recover (h : Witnesses B q V) (n : ℕ) (t : View K) :
    gameAt U r B q n (treeSystem t).frame [] ↔
      playOn (Cost.reading (loc K W _) (timedCert B q h n) (Accept U r)) t := by
  unfold gameAt
  change SerialTotal (J := up K) (slotEdges treeEdges) [] (Prod.fst ∘ t) (decoded U r B q Finset.univ.toList n (treeSystem t).frame) ↔ _
  rw [total_functional (J := K) (slot_edges_total tree_serial) _ _ _ ((slot_resolution _).mpr rfl)
    (fun s => (slot_resolution s).mp)]
  unfold playOn
  apply iff_of_eq
  apply congrArg (exposedGame (skeleton (Prod.fst ∘ t)))
  funext u
  change display (tracks U r B q n treeEdges (slot u))
    (serialBits Finset.univ.toList treeEdges (slot u) (Prod.snd ∘ t)) = _
  rw [track_functional U r B q h,carrier,sample_ink]
  exact report_eq _ _ _

end OrderedGraph
end Index
