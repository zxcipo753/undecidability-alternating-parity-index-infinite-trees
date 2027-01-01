module
public import Index.CutCorrect
public import Index.NumericReductions
@[expose] public section
namespace Index
namespace Effective

def layers (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 => ((2^k * 2^k) * ((layers k n).1 * (layers k n).1),2 * (layers k n).2 + 1)

def witnessSize (q w : ℕ) :=
  let a := layers (q*w) (q*w)
  2^q * (a.1 * (2^(a.2 * a.2) * (2*a.2 + 3)))

theorem layers_rec : Primrec₂ layers := by
  have h : Primrec₂ (fun k (p : ℕ × ℕ × ℕ) =>
      ((2^k * 2^k) * (p.2.1 * p.2.1),2 * p.2.2 + 1) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ) := by
    unfold Primrec₂
    program
  apply (Primrec.nat_rec (.const (1,0)) h).of_eq
  intro k n
  induction n with
  | zero => rfl
  | succ n ih => simp only [layers]; rw [← ih]

theorem witness_rec : Primrec₂ witnessSize := by
  unfold Primrec₂ witnessSize
  dsimp only
  program
  all_goals exact layers_rec.comp (by program) (by program)

variable {Q A : Type}

def count (l : Listing Q) := @Fintype.card Q (enumerated l)

theorem count_eq (l : Listing Q) [Fintype Q] : count l = Fintype.card Q := by
  unfold count
  congr 1
  exact Subsingleton.elim _ _

theorem bit_card (X : Type) [Fintype X] [Fintype (X → Bool)] :
    Fintype.card (X → Bool) = 2 ^ Fintype.card X := by
  classical
  let e : (X → Bool) ≃ Set X :=
    ⟨fun f x => f x = true,fun p x => decide (x ∈ p),
      by intro f; funext x; apply Bool.eq_iff_iff.mpr; exact decide_eq_true_iff,by intro p; ext x; exact decide_eq_true_iff⟩
  exact (Fintype.card_congr e).trans Fintype.card_set

theorem layers_size [Fintype Q] (l : Listing Q) (n : ℕ) :
    (count (layerMonitor l n).states,count (layerMonitor l n).names) =
    layers (Fintype.card Q) n := by
  classical
  induction n with
  | zero =>
    simp only [layerMonitor,emptyMonitor,layers,count_eq,Fintype.card_unit,Fintype.card_empty]
  | succ n ih =>
    let M := layerMonitor l n
    let _ := enumerated M.states
    let _ := enumerated M.names
    rw [layers,← ih]
    change (count (addLayer l M).states,count (addLayer l M).names) =
      (_, _)
    simp only [addLayer,Cohort,count_eq,Fintype.card_prod,bit_card,
      Fintype.card_bool,Fintype.card_option]
    rfl

theorem bundle_size (J : Band) (s : Listing Q) :
    count (bundleList (watchMonitor J s) s) = witnessSize (count s) J.width := by
  classical
  let _ := enumerated s
  let l := listPair s (listFin J.width)
  let _ := enumerated l
  let M := fullMonitor l
  let _ := enumerated M.states
  let _ := enumerated M.names
  have h : (count M.states,count M.names) = layers (count s*J.width) (count s*J.width) := by
    unfold M fullMonitor
    rw [layers_size, count_eq]
    have he : @Fintype.card (Q × Fin J.width) (enumerated l) =
        Fintype.card Q * J.width := by
      rw [Subsingleton.elim (enumerated l) (instFintypeProd Q (Fin J.width))]
      simp only [Fintype.card_prod,Fintype.card_fin]
    rw [he]
  unfold witnessSize
  rw [← h]
  change count (listPair (listBits s)
    (listPair M.states (listPair (listBits (listPair M.names M.names))
      (listFin (recentBand M.Name).width)))) = _
  simp only [count_eq,Fintype.card_prod,bit_card,Fintype.card_fin,recentBand]

variable {L : Tree A → Prop}

theorem bounded_tree (x : Presentation L) (h : ∃ t, L t) :
    ∃ t, Generated (Fin (witnessSize (count x.states) x.band.width)) t ∧ L t := by
  classical
  let M := watchMonitor x.band x.states
  let _ := x.states.eq
  let _ := enumerated (bundleList M x.states)
  have eq := fun t => (remove_alternation M x.test x.start t).trans (x.spec t)
  obtain ⟨u,w⟩ := h
  obtain ⟨t,⟨q,f,a,rfl⟩,v⟩ := generate_tree (bundleRules M x.test) (bundleStart M x.start)
    ((nondet_nonempty _ _).mpr ⟨u,(eq u).mpr w⟩)
  refine ⟨_,?_,(eq _).mp v⟩
  rw [← bundle_size]
  let e := Fintype.equivFin (BundleState M)
  let g := fun i b => e (f (e.symm i) b)
  refine ⟨e q,g,a ∘ e.symm,?_⟩
  have aeq : ∀ u, sprout (e q) (fun _ => g) u = e (sprout q (fun _ => f) u) := by
    intro u
    induction u with
    | nil => rfl
    | cons d u ih => simp [sprout,g,ih]
  funext u
  change a _ = a (e.symm (sprout (e q) (fun _ => g) u))
  rw [aeq,Equiv.symm_apply_apply]

end Effective
end Index
