module
public import Index.OrderedMonitor
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open Mark
theorem low_fit (w : 3 ≤ J.width) (high : 3 ≤ K.width) :
    GameFit false K J := by
  obtain ⟨p,n,d⟩ := guard_formula false w high
  obtain ⟨a,k⟩ := adjacent_pair high false
  obtain ⟨f,h⟩ := two_fit a w
  let B := withQueries (forecast a)
  have o : OrderedTest rises B := SerialProof.ordered_queries (forecast_positive a)
  have s : Supports B [a.low,a.high] := fun q x => forecast_support a q (x.1,flagsOf x)
  have l : LinearDirections B := fun q x => linear_forecast a q (x.1,flagsOf x)
  obtain ⟨z,r,g⟩ := noticeAt (widen B f) none true
    (fun q x y t P => o q x y t (fun z => P (z.1,z.2.1,f z.2.2)))
  refine ⟨.conj p z,⟨⟨n.1,r.1⟩,n.2,r.2⟩,fun X M m x v y u => ?_⟩
  change (interp M p Empty.elim x ∧ interp M z Empty.elim x) ↔ _
  rw [d X M m x v y u,g,choices_exact m (linear_rename B l f),serial_win_exact m]
  apply and_congr_right
  intro all
  refine exists_congr fun t => and_congr_right fun b => ?_
  have good : Valid ((Prod.fst ∘ M.label) ∘ t) ((ordinary ∘ v) ∘ t)
      ((flagsOf ∘ M.label) ∘ t) := fun j i => ((y _).2.2 _ (u t b j i)).1
  exact (rename_index s h _ none).trans ⟨forecast_extract k good (all t b),forecast_build k good⟩

theorem high_fit (w : 3 ≤ G.width) : GameFit true (up G) G := by
  let K := up G
  obtain ⟨p,n,d⟩ := guard_formula true w (show 3 ≤ K.width from w)
  let B := directStep K
  let f := fun i : Color (up K) => (i : Color G)
  let L := List.finRange (up K).width
  have sup : Supports B L := fun _ _ _ _ h => B.mono _ _ _ _ (fun a => h a (by simp [L]))
  have eq : ∀ i, color (up K) i = color G (f i)+1+1 := by
    intro i; simp only [K,color,up,f]; omega
  have ren : Renames (K := G) L f := ⟨by intro i _; rw [eq,parity_succ,parity_succ,Bool.not_not],
    by intro i _ j _; rw [eq,eq]; omega⟩
  have o : OrderedTest rises (widen (K := G) B f) := by
    intro q x y m P
    simp only [widen,B,directStep,m.1]
    exact allow_mono (rise_raw m) (fun _ => id)
  obtain ⟨z,r,g⟩ := noticeAt _ () true o
  refine ⟨.conj p z,⟨⟨n.1,r.1⟩,n.2,r.2⟩,fun X M m x v y u => ?_⟩
  change (interp M p Empty.elim x ∧ interp M z Empty.elim x) ↔ _
  rw [d X M m x v y u,g,choices_exact m (linear_rename (K := G) B direct_linear f),serial_win_exact m]
  refine and_congr Iff.rfl (exists_congr fun t => and_congr_right fun b => ?_)
  let a := (Prod.fst ∘ M.label) ∘ t
  let l := (ordinary ∘ v) ∘ t
  refine (rename_index sup ren _ ()).trans ?_
  apply embed (mod_bound a l) (fun i => (i,())) (fun _ _ k => congrArg Prod.fst k) _ []
  intro i Y
  change legal (a i).1 (l i) (fun j => Y (priority a i) (j::i,())) ↔
    allow (a i).1 (raw (M.label (t i))) (fun j => Y (priority a i) (j::i,()))
  cases c : (a i).1
  · exact (((y _).2.2 _ (u t b i c)).2 rfl _).symm
  · rfl

theorem outside {b : Bool} (h : GameFit b K J) :
    ∃ p : Mu J Bool (Notice K) Empty, SerialProof.Ready Empty.elim rises p ∧
      ∀ (X : Type) (M : LampFrame (Letter (up K)) X), FullEdges M.edge →
        ∀ (H : Feed K J Bool) (v : X → Value), (∀ y, ValidPoint b (v y) ((sampleAt M H).label y)) →
          ∀ x, interp M (insertQueries H p) Empty.elim x ↔
            SerialTotal (slotEdges M.edge) x (Prod.fst ∘ M.label) v := by
  obtain ⟨t,n,d⟩ := h
  obtain ⟨l,nl,el⟩ := noticeAt (everywhere J (above (J := K))) () false
    (fun _ _ _ h _ w => ⟨fun z => h.2 _ (w.1 ((congrArg Prod.fst h.1).trans z)),w.2⟩)
  obtain ⟨u,nu,eu⟩ := noticeAt (somewhere J (peakAt (J := K))) () true
    (fun _ _ _ h _ => Or.imp (fun p => ⟨(congrArg Prod.fst h.1).symm.trans p.1,h.2 _ p.2⟩) id)
  let p := Mu.conj l (.disj u t)
  have np : SerialProof.Ready Empty.elim rises p := ⟨⟨nl.1,nu.1,n.1⟩,nl.2,nu.2,n.2⟩
  refine ⟨p,np,fun X M m H v ok x => ?_⟩
  rw [insert_eval H p np.2]
  let F := sampleAt M H
  have k : serial F := slot_edges_total m
  change (interp F l Empty.elim x ∧ (interp F u Empty.elim x ∨ interp F t Empty.elim x)) ↔
    SerialTotal F.edge x (Prod.fst ∘ F.label) v
  rw [el,eu,all_choices k (linear_all _ _),choices_exact k (linear_some _ _)]
  simp only [all_exact,some_exact,above,peakAt,SerialTotal,Function.comp_apply,
    (show ∀ y, (F.label y).2 (.inl false) ↔ v y ≠ .bottom from fun y => (ok y).1),
    (show ∀ y, (F.label y).2 (.inl true) ↔ v y = .top from fun y => (ok y).2.1)]
  apply and_congr_right
  intro bot
  by_cases z : ∃ t, Resolution F.edge x t ∧ ∃ i, (F.label (t i)).1.1 = false ∧ v (t i) = .top
  · exact iff_of_true (Or.inl z) (Or.inl z)
  refine or_congr Iff.rfl (d X F k x v ok ?_)
  intro w r i a
  have u := bot w r i a
  cases e : v (w i) with
  | bottom => exact (u e).elim
  | top => exact (z ⟨w,r,i,a,e⟩).elim
  | letter => rfl

end OrderedGraph
end Index
