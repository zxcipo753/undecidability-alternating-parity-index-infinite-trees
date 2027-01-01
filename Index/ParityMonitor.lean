module
public import Index.LosingThreads
@[expose] public section
namespace Index

variable {Q : Type}

structure ParityMonitor (Q : Type) where
  band : Band
  State : Type
  all : Listing State
  first : State
  delta : State → Slice Q → State
  rank : State → Color band
  correct : ∀ (w : ℕ → Slice Q) (v : ℕ → State), (∀ i, v (i+1) = delta (v i) (w i)) →
    (Good true (fun i => color band (rank (v i))) ↔ ¬ ThreadHit w)

def recentBand (I : Type) [Fintype I] : Band := ⟨0,2 * Fintype.card I + 3,by omega⟩

def parityMonitor (st : Listing Q) : ParityMonitor Q := by
  letI := enumerated st
  let M := fullMonitor st
  letI := enumerated M.names
  let K := recentBand M.Name
  let S := M.State × Recent M.Name × Color K
  let next := fun (x : S) (s : Slice Q) =>
    let e := M.event s x.1
    let k : Color K := ⟨emitRank x.2.1 e,Nat.lt_succ_of_le (rank_cap _ _)⟩
    (M.update s x.1,updateRecent x.2.1 e,k)
  refine ⟨K,S,listPair M.states (listPair (listBits (listPair M.names M.names)) (listFin K.width)),
    (M.first,fun _ => false,base K),next,fun x => x.2.2,?_⟩
  intro w v path
  let r := fun i => (v i).2.1
  let e := fun i => M.event (w i) (v i).1
  have a := monitor_exact st w (fun i => (v i).1) (fun i => congrArg Prod.fst (path i))
  have b := recency_exact (r := r) (e := e) (fun i => congrArg (fun x : S => x.2.1) (path i))
  have eq : (fun i => color K (v (1+i)).2.2) = fun i => emitRank (r i) (e i) := by
    funext i
    rw [Nat.add_comm 1 i,path i]
    exact Nat.zero_add _
  exact (good_tail (u := fun i => color K (v i).2.2) 1).symm.trans
    ((iff_of_eq (congrArg (Good true) eq)).trans (b.trans (not_congr a)))

def watchMonitor (J : Band) (st : Listing Q) : ParityMonitor (WatchState J Q) :=
  parityMonitor (listPair st (listFin J.width))

variable {J : Band}

theorem check_rows (M : ParityMonitor (WatchState J Q)) (r : Tree (Row J Q))
    (v : Tree M.State) (step : ∀ u d, v (d::u) = M.delta (v u) (badSlice (r u) d)) :
    (∀ p, Down p → Good true (fun i => color M.band (M.rank (v (p i))))) ↔ SafeRows r := by
  rw [safe_iff]
  have eq : ∀ (p : ℕ → Addr) (d : ℕ → Bool), (∀ i, p (i+1) = d i :: p i) →
      (Good true (fun i => color M.band (M.rank (v (p i)))) ↔
        ¬ ThreadHit (fun i => badSlice (r (p i)) (d i))) := by
    intro p d a
    apply M.correct _ (fun i => v (p i))
    intro i
    rw [a i,step]
  constructor
  · exact fun h p d a => (eq p d a).mp (h p (fun i => ⟨d i,a i⟩))
  · intro h p down
    choose d a using down
    exact (eq p d a).mpr (h p d a)

end Index
