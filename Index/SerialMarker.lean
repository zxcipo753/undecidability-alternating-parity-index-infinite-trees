module
public import Index.FramePaint
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

abbrev Bare (J : Band) := Letter J × Unit
abbrev Ground (J K : Band) := Mu K Bool (Bare J) Empty

def marker (J : Band) : Scheme J Bool (Bare J) Unit where
  step M x _ P :=
    let a := (M.label x).1
    chooseAt a.1 (fun d => realize a.1 M.edge d x (P (a.2,())))
  mono _ _ _ _ _ h := choice_mono (fun _ => realize_mono (fun _ _ => h _ _))

theorem marker_print (J : Band) : Printable (marker J) Eq := by
  intro V r H n
  let exit := fun (a : Letter J) (d : Bool) =>
    if a.1 then Mu.dia d (H (a.2,())) else Mu.box d (H (a.2,()))
  let f := fun (a : Letter J) => Mu.conj (.atom (fun t : Bare J => decide (t.1 = a)))
    (positiveDNF (exit a) (chooseAt a.1))
  refine ⟨fun _ => many true f Finset.univ.toList,fun _ => many_ready _ _ _ ?_,?_⟩
  · intro a
    have v : Ready r Eq (positiveDNF (exit a) (chooseAt a.1)) :=
      dnf_ready _ _ (fun _ => by unfold exit; split <;> exact n _)
    exact ⟨⟨trivial,v.1⟩,(eq_pos (.atom _)),v.2⟩
  · intro X M v x q
    have eq (a : Letter J) : interp M (f a) v x ↔ (M.label x).1 = a ∧
        chooseAt a.1 (fun d => realize a.1 M.edge d x (interp M (H (a.2,())) v)) := by
      change (decide ((M.label x).1 = a) = true ∧
        interp M (positiveDNF (exit a) (chooseAt a.1)) v x) ↔ _
      rw [decide_eq_true_eq,dnf_exact _ _ _ _ _ (fun _ _ h => choice_mono h)]
      cases a with
      | mk b k => cases b <;> rfl
    simp only [many_some,Finset.mem_toList,Finset.mem_univ,true_and,eq,exists_eq_left']
    rfl

noncomputable def beacon (M : Frame Bool (Bare J) X) (x : X) : Bool :=
  decide (Win (runScheme (marker J) M) true (x,()))

def plain (t : Board J) := treeSystem (fun i => (t i,()))

theorem beacon_tree (t : Board J) (u : Addr) :
    beacon (plain t).frame u = decide (W (subtree t u)) := by
  let f := fun y : Addr => (y ++ u,())
  have inj : Function.Injective f := by intro i j h; simpa [f] using h
  have e := embed (H := runScheme (marker J) (plain t).frame)
    (board_bound (subtree t u)) f inj (by
      intro z P
      change chooseAt (t (z ++ u)).1 (fun d => P (color J (t (z ++ u)).2) (f (d::z))) ↔
        chooseAt (t (z ++ u)).1 (fun d =>
          realize (t (z ++ u)).1 treeEdges d (z ++ u)
            (fun y => P (color J (t (z ++ u)).2) (y,())))
      cases (t (z ++ u)).1 <;> simp [realize,treeEdges,f]) []
  exact Bool.eq_iff_iff.mpr (by rw [beacon,decide_eq_true_eq,decide_eq_true_eq]; exact e)

theorem marker_formula (J : Band) :
    ∃ p : Ground J J, p.ranked Empty.elim ∧ ∀ (X : Type) (M : Frame Bool (Bare J) X) x,
      interp M p Empty.elim x ↔ beacon M x = true := by
  obtain ⟨p,n,v⟩ := ranked_scheme _ (marker_print J) ()
  exact ⟨p,n.1,fun X M x => (v X M x).trans decide_eq_true_iff.symm⟩

def checkBit (p q : Ground J K) (f : Letter (up J) × Bool → Bool) : Ground J K :=
  .disj (.conj (.atom (fun z => f (z.1,true))) p) (.conj (.atom (fun z => f (z.1,false))) q)

noncomputable def light (M : Frame Bool (Bare J) X) : LampFrame (Letter (up J)) X :=
  ⟨fun x => ((M.label x).1,beacon M x),M.edge⟩

def lights (s : Palette J K) (p : Ground J K) (t : Probe J (Letter (up J))) :=
  paint s (checkBit p (.atom (fun _ => true))) t

theorem lights_ready (s : Palette J K) (p : Ground J K) (n : p.ranked Empty.elim)
    (t : Probe J (Letter (up J))) (m : Green t) : (lights s p t).ranked Empty.elim := by
  rw [show (Empty.elim : Empty → Color K) = s.f ∘ Empty.elim from funext fun i => i.elim]
  exact paint_rank s (checkBit p (.atom (fun _ => true))) t (varyBit (· ≤ ·)) (fun _ _ => ⟨⟨trivial,n⟩,trivial,trivial⟩) _ m

theorem lights_eval (s : Palette J K) (p : Ground J K) (t : Probe J (Letter (up J))) (m : Green t)
    (M : Frame Bool (Bare J) X) (h : ∀ x, interp M p Empty.elim x ↔ beacon M x = true) :
    interp M (lights s p t) Empty.elim = interp (light M) t Empty.elim := by
  apply paint_eval s _ M _ _ _ t m.2
  intro f a x
  change ((f ((M.label x).1,true) = true ∧ interp M p Empty.elim x) ∨
    (f ((M.label x).1,false) = true ∧ true = true)) ↔ f ((M.label x).1,beacon M x) = true
  rw [h]
  cases beacon M x
  · simp
  · simp only [and_true]
    exact or_iff_left_of_imp (a _ _ ⟨rfl,show false ≤ true by decide⟩)

theorem two_sided (s : Palette J K) (r : Palette (up J) K) (t : Probe J (Letter (up J)))
    (n : t.ranked Empty.elim) :
    ∃ p : Ground J K, p.ranked Empty.elim ∧
      ∀ (X : Type) (M : Frame Bool (Bare J) X),
        interp M p Empty.elim = interp (light M) t Empty.elim := by
  obtain ⟨m,nm,w⟩ := marker_formula J
  let g := invert (J := up J) (reband (twice J) m)
  let H := checkBit (reband s m) (reband r g)
  have v : g.ranked Empty.elim := invert_rank _ _ (reband_rank _ _ nm)
  have a : ∀ f, (H f).ranked Empty.elim :=
    fun _ => ⟨⟨trivial,reband_rank _ _ nm⟩,trivial,reband_rank _ _ v⟩
  refine ⟨paint s H t,?_,fun X M => ?_⟩
  · rw [show (Empty.elim : Empty → Color K) = s.f ∘ Empty.elim from funext fun i => i.elim]
    exact paint_rank s H t Eq (fun _ _ => a _) _ ⟨n,eq_pos t⟩
  · apply paint_eval s H M _ Eq _ t (eq_pos t)
    intro f _ x
    change ((f ((M.label x).1,true) = true ∧ interp M (reband s m) Empty.elim x) ∨
      (f ((M.label x).1,false) = true ∧ interp M (reband r g) Empty.elim x)) ↔
      f ((M.label x).1,beacon M x) = true
    rw [reband_eval,reband_eval]
    unfold g
    rw [invert_closed,reband_eval,w]
    cases beacon M x <;> simp

end SerialProof
end Index
