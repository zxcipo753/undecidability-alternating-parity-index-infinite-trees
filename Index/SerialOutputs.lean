module
public import Index.PaintNumbers
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open SyntaxCode Effective

variable (E : Alphabet (Letter J)) (bl : Listing (Bare J)) (cl : Listing (Letter (up J) × Bool))

def Output (K : Band) (t : Probe J (Letter (up J))) (n : ℕ) :=
  ∃ p : Ground J K, number listUnit Eq (unlabel E p) = n ∧ p.ranked Empty.elim ∧
    ∀ (X : Type) (M : Frame Bool (Bare J) X) x,
      interp M p Empty.elim x ↔ attachGame M x (interp (light M) t Empty.elim)

include bl in
theorem coded_upper (s : Palette J K) (d : Palette (up J) K)
    (k : ℕ) (offset : ∀ c, (s.f c).val = c.val + k) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ t : Probe J (Letter (up J)), t.ranked Empty.elim →
      Output E K t (f (relNum cl Empty.elim t)) := by
  obtain ⟨m,nm,w⟩ := marker_formula J
  let g := invert (J := up J) (reband (twice J) m)
  let H := checkBit (reband s m) (reband d g)
  have v : g.ranked Empty.elim := invert_rank _ _ (reband_rank _ _ nm)
  have a : ∀ f, (H f).ranked Empty.elim :=
    fun _ => ⟨⟨trivial,reband_rank _ _ nm⟩,trivial,reband_rank _ _ v⟩
  obtain ⟨f,c,h⟩ := composite_rec k s offset E bl cl (reband s m) H
  refine ⟨f,c,fun t n => ⟨_,(h t).symm,combine_rank (reband_rank _ _ nm) ?_,fun X M => ?_⟩⟩
  · rw [show (Empty.elim : Empty → Color K) = s.f ∘ Empty.elim from funext fun i => i.elim]
    exact paint_rank s H t Eq (fun _ _ => a _) _ ⟨n,eq_pos t⟩
  · have z : interp M (paint s H t) Empty.elim = interp (light M) t Empty.elim := by
      apply paint_eval s H M _ Eq _ t (eq_pos t)
      intro u _ x
      change ((u ((M.label x).1,true) = true ∧ interp M (reband s m) Empty.elim x) ∨
        (u ((M.label x).1,false) = true ∧ interp M (reband d g) Empty.elim x)) ↔
        u ((M.label x).1,beacon M x) = true
      rw [reband_eval,reband_eval]
      unfold g
      rw [invert_closed,reband_eval,w]
      cases beacon M x <;> simp
    exact combine_meaning M (by rw [reband_eval]; exact w X M) _
      (fun y => Iff.of_eq (congrFun z y))

include bl in
theorem pair_numbers :
    ∃ f : ℕ → ℕ × ℕ, Primrec f ∧ ∀ t : Probe J (Letter (up J)), t.ranked Empty.elim →
      let z := f (relNum cl Empty.elim t)
      ∃ (p : Mu (larger J) Unit Unit Empty) (q : Mu (larger (up J)) Unit Unit Empty),
        number listUnit Eq p = z.1 ∧ number listUnit Eq q = z.2 ∧
        p.ranked Empty.elim ∧ q.ranked Empty.elim ∧
        (∀ fin, FrameEquivalent false fin p q) ∧
        ∀ {K : Band} (u : Ground J K),
          (∀ (X : Type) (M : Frame Bool (Bare J) X), FullEdges M.edge → ∀ x,
            interp M u Empty.elim x ↔ attachGame M x (interp (light M) t Empty.elim)) →
          ∀ fin, FrameEquivalent false fin (unlabel E u) p := by
  obtain ⟨f,c,v⟩ := coded_upper E bl cl (first J) (next J) 0 (fun _ => rfl)
  obtain ⟨g,d,w⟩ := coded_upper E bl cl (second J) (first (up J)) 1 (fun _ => rfl)
  refine ⟨_,c.pair d,fun t n => ?_⟩
  obtain ⟨p,h,r,l⟩ := v t n
  obtain ⟨q,i,s,y⟩ := w t n
  exact ⟨_,_,h,i,(unlabel_ranked E p).mpr r,(unlabel_ranked E q).mpr s,
    fun _ _ M _ => unlabel_equiv E p q (fun X F _ x => (l X F x).trans (y X F x).symm) M,
    fun {_} u a _ _ M _ =>
      unlabel_equiv E u p (fun X F m x => (a X F m x).trans (l X F x).symm) M⟩

end SerialProof
end Index
