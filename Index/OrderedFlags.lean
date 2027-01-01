module
public import Index.OrderedSignals
public import Index.OrderedMonitor
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

variable {D : Type}

open Mark

theorem query_ok {M : LampFrame (Letter (up K)) X} {x : X}
    {T : SideTests A (Ink K W) D} {s : A → Line K W D}
    {c d a : Probe J (Letter (up K))} {w u : Bool → Probe J (Letter (up K))}
    {b : Bool} (good : GoodReport (signals T s))
    (cl : interp M c Empty.elim x ↔ Bad s)
    (facts : ¬ Bad s →
      (interp M d Empty.elim x ↔ readAt T.base s) ∧
      (interp M a Empty.elim x ↔ certificates T s) ∧
      (∀ i, interp M (w i) Empty.elim x ↔ mismatch T s i) ∧
      (if b then ∀ i, interp M (u i) Empty.elim x
       else Accurate (signals T s) (fun i => interp M (u i) Empty.elim x))) :
    ValidPoint b (display T s) ((sampleAt M (circuit c d a w u)).label x) := by
  let N := (sampleAt M (circuit c d a w u)).label x
  by_cases t : Bad s
  · rw [display,ite_eq_left t]
    exact ⟨iff_of_true (.inl (cl.mpr t)) (by decide),iff_of_true (.inl (cl.mpr t)) rfl,
      fun _ k => by contradiction⟩
  obtain ⟨db,tb,wb,ub⟩ := facts t
  have nc : ¬interp M c Empty.elim x := mt cl.mp t
  have ex := extremes (signals T s)
  rw [display,ite_eq_right t]
  refine ⟨(or_iff_right nc).trans ((or_congr db tb).trans ex.1.symm),
    (or_iff_right nc).trans ((and_congr db (and_congr tb
      (and_congr (wb false) (wb true)))).trans ex.2.symm),fun f e => ?_⟩
  have he : ∀ i, N.2 (.inr (some (false,i))) ↔ rawFlags (signals T s) (.hard i) :=
    fun i => and_congr db (and_congr tb (wb _))
  cases b
  · have eq : flagsOf N = flags (forecastsFor (signals T s)
        (fun i => interp M (u i) Empty.elim x)) :=
      congr (congr (congrArg Flags.mk (propext tb)) (funext fun i => propext (he i)))
        (funext fun i => propext (and_congr db Iff.rfl))
    change Table f (flagsOf N) ∧ _
    rw [eq]
    exact ⟨accurate_table good ub _ e,by simp⟩
  · have eq : raw N = rawFlags (signals T s) := by
      funext i
      apply propext
      rcases i with _|i|i
      · exact tb
      · exact he i
      · exact (and_iff_left ((show ∀ i, interp M (u i) Empty.elim x from ub) i)).trans db
    have d' := Cost.direct_table good e
    change Table f (adjusted (raw N)) ∧ _
    rw [eq]
    exact ⟨d'.1,fun _ => d'.2⟩

variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Ink K W) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated K W) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Page K W → Prop}


variable (o : List (Cost.Port K W (Ledger K W L S)))
noncomputable def decoded (n : ℕ) (M : LampFrame Z X) (x : X) :=
  display (tracks U r B q n M.edge x) (SerialProof.lit o M x)

theorem decoded_good (h : Witnesses B q V) (n : ℕ) (nm : NoMeet (Accept U r) (V n))
    (M : LampFrame Z X) (m : FullEdges M.edge) (x : X) :
    GoodReport (signals (tracks U r B q n M.edge x) (SerialProof.lit o M x)) :=
  signal_good _ _ (reachable_serial m x) (sideRoot _ x) nm
    (fun _ a _ u => box_resolution a _ u) (track_sound B q h n (reachable_serial m x) _)

variable [Fintype W] [∀ i, Fintype (S i)]
noncomputable def gameAt (n : ℕ) (M : LampFrame (Letter (up K)) X) (x : X) :=
  SerialTotal (slotEdges M.edge) x (Prod.fst ∘ M.label)
    (decoded U r B q Finset.univ.toList n M)

end OrderedGraph
end Index
