module
public import Index.Preload
@[expose] public section
namespace Index
open Turing
variable {G Q : Type} [Inhabited G]

def running (l : List G) (c : Config Q (Sheet G)) : Config (Load Q l.length) (Sheet G) :=
  ⟨.inr c.control,c.head,c.tape⟩

theorem loader_step (M : MachineRule Q (Sheet G)) (l : List G) (c : Config Q (Sheet G)) :
    stepConfig (loader M l) (running l c) = (stepConfig M c).map (running l) := by
  simp only [stepConfig,loader,running,Option.map_map]
  rfl

variable [Inhabited Q] {M : TM0.Machine G Q} {S : Finset Q}

theorem fold_init (l : List G) : folded 0 (Turing.Tape.mk₁ l) = beginSheet l := by
  funext i
  simp only [folded,beginSheet,sub_zero,Tape.mk₁,Tape.mk₂,Tape.mk'_nth_nat,ListBlank.nth_mk]
  have e : (Turing.Tape.mk' (ListBlank.mk []) (ListBlank.mk l)).nth (Int.negSucc i) =
      (ListBlank.mk ([] : List G)).nth i := rfl
  rw [e,ListBlank.nth_mk]
  simp [List.getI_eq_getElem?_getD]

theorem simulate_reaches (h : TM0.Supports M S) (l : List G) {d : TM0.Cfg G Q}
    (r : StateTransition.Reaches (TM0.step M) (TM0.init l) d) :
    ∃ (p : ℤ) (m : d.q ∈ S),
      Occurs (loader (foldMachine h) l) (running l (foldedConfig p d m)) := by
  induction r with
  | refl =>
    refine ⟨0,h.1,?_⟩
    unfold running foldedConfig TM0.init
    dsimp only
    rw [fold_init]
    exact input_ready _ _ rfl
  | tail _ e ih =>
    obtain ⟨p,m,z⟩ := ih
    obtain ⟨u,k,s⟩ := fold_step h m e p
    exact ⟨u,k,occurs_next z (by rw [loader_step,s]; rfl)⟩

theorem fold_span (p : ℤ) (T : Turing.Tape G) {t n : ℕ} (b : distance p ≤ t)
    (far : ∀ i, t ≤ i → folded p T i = (false,default,default))
    (h : T.right₀.nth n ≠ default) : n ≤ t+t+1 := by
  by_contra! lt
  rw [Tape.right₀_nth] at h
  apply h
  have e : (t : ℤ) ≤ p + n := by
    cases p <;> simp only [distance,Int.ofNat_eq_natCast,Int.negSucc_eq] at * <;> omega
  have z := congrArg (fun x => x.2.1) (far (p+n).toNat (by omega))
  change T.nth (((p+n).toNat : ℤ) - p) = default at z
  rwa [show ((p+n).toNat : ℤ) - p = (n : ℤ) by omega] at z

theorem slow_blank (h : TM0.Supports M S) (l : List G) {y : ListBlank G}
    (m : y ∈ TM0.eval M l) {n : ℕ} (p : y.nth n ≠ default) :
    let B := loader (foldMachine h) l
    Halts B ∧ ∀ t, computation B t = none → n ≤ t+t+1 := by
  obtain ⟨d,u,rfl⟩ := (Part.mem_map_iff _).mp m
  obtain ⟨r,e⟩ := StateTransition.mem_eval.mp u
  obtain ⟨a,v,hv⟩ := simulate_reaches h l r
  refine ⟨occurs_end hv (by rw [loader_step,fold_stop h v e]; rfl),?_⟩
  intro t dead
  obtain ⟨k,atK⟩ := hv
  have lt : k < t := by
    by_contra! ge
    have z := dead_stays dead ge
    rw [atK] at z
    contradiction
  obtain ⟨head,far⟩ := visited atK
  exact fold_span a d.Tape (head.trans lt.le) (fun i w => far i (lt.le.trans w)) p

end Index
