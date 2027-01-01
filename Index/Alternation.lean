module
public import Index.ParityMonitor
public import Index.SmallPositive
@[expose] public section
namespace Index

variable {A Q : Type} {J : Band} {B : Test J A Q}

abbrev BundleState (M : ParityMonitor (WatchState J Q)) := (Q → Bool) × M.State

def bundleStart [DecidableEq Q] (M : ParityMonitor (WatchState J Q)) (q : Q) : BundleState M :=
  (fun y => decide (y = q),M.first)

def bundleRules (M : ParityMonitor (WatchState J Q)) (B : Test J A Q) :
    NPTA M.band A (BundleState M) :=
  fun x a k f => k = M.rank x.2 ∧ ∃ r : Row J Q,
    FitsRow B x.1 a r (fun d => (f d).1) ∧
    ∀ d, (f d).2 = M.delta x.2 (badSlice r d)

theorem remove_alternation [DecidableEq Q] (M : ParityMonitor (WatchState J Q))
    (B : Test J A Q) (q : Q) (t : Tree A) :
    NRun (bundleRules M B) (bundleStart M q) t ↔ Accept B q t := by
  rw [rows_iff]
  constructor
  · rintro ⟨s,c,z,v,good⟩
    have rank : ∀ u, c u = M.rank (s u).2 := fun u => (v u).1
    choose r valid step using fun u => (v u).2
    refine ⟨fun u => (s u).1,r,congrArg Prod.fst z,valid,?_⟩
    rw [funext rank] at good
    exact (check_rows M r (fun u => (s u).2) step).mp good
  · rintro ⟨x,r,z,valid,safe⟩
    let v := sprout M.first (fun u y d => M.delta y (badSlice (r u) d))
    exact ⟨fun u => (x u,v u),fun u => M.rank (v u),Prod.ext z rfl,
      fun u => ⟨rfl,r u,valid u,fun _ => rfl⟩,
      (check_rows M r v (fun _ _ => rfl)).mpr safe⟩

def bundleList (M : ParityMonitor (WatchState J Q)) (st : Listing Q) :=
  listPair (listBits st) M.all

def rowList (J : Band) (st : Listing Q) : Listing (Row J Q) :=
  listBits (listPair st (listPair listBool (listPair st (listFin J.width))))

def bundleRead (M : ParityMonitor (WatchState J Q)) (st : Listing Q) (b : BoolTable B)
    (x : BundleState M) (a : A) (k : Color M.band) (f : Bool → BundleState M) : Bool :=
  letI := enumerated st
  letI := M.all.eq
  letI := enumerated (rowList J st)
  decide (k = M.rank x.2 ∧ ∃ r : Row J Q,
    ((∀ q, x.1 q = true → b.read q a (fun z => r (q,z)) = true) ∧
      ∀ q z, r (q,z) = true → (f z.1).1 z.2.1 = true) ∧
    ∀ d, (f d).2 = M.delta x.2 (badSlice r d))

theorem bundle_read (M : ParityMonitor (WatchState J Q)) (st : Listing Q) (b : BoolTable B)
    (x : BundleState M) (a : A) (k : Color M.band) (f : Bool → BundleState M) :
    bundleRead M st b x a k f = true ↔ bundleRules M B x a k f := by
  simp only [bundleRead,decide_eq_true_eq,b.spec,bundleRules,FitsRow]

def altNonempty (al : Listing A) (st : Listing Q) (b : BoolTable B) (q : Q) : Bool :=
  let M := watchMonitor J st
  ndNonempty al (bundleList M st) M.band (bundleRead M st b) (@bundleStart Q J st.eq M q)

theorem alt_nonempty_exact (al : Listing A) (st : Listing Q) (b : BoolTable B) (q : Q) :
    altNonempty al st b q = true ↔ ∃ t, Accept B q t := by
  let _ := st.eq
  unfold altNonempty
  rw [nd_nonempty_exact _ _ _ (bundle_read _ st b)]
  exact exists_congr (fun t => remove_alternation _ B q t)

theorem regular_tree {L : Tree A → Prop} (reg : Regular L) (h : ∃ t, L t) :
    ∃ (X : Type) (_ : Fintype X) (t : Tree A), Generated X t ∧ L t := by
  classical
  obtain ⟨K,S,f,D,q,e⟩ := reg
  let st : Listing S := ⟨Finset.univ.toList,by simp,inferInstance⟩
  let M := watchMonitor K st
  let _ := enumerated (bundleList M st)
  have eq := fun t => (remove_alternation M D q t).trans (e t)
  obtain ⟨u,w⟩ := h
  obtain ⟨t,a,v⟩ := generate_tree (bundleRules M D) (bundleStart M q)
    ((nondet_nonempty _ _).mpr ⟨u,(eq u).mpr w⟩)
  exact ⟨_,inferInstance,t,a,(eq t).mp v⟩

theorem unrestricted_positive {L : Tree Bool → Prop} (reg : Regular L) (inc : UpwardBits L) :
    ∃ K, PositiveLetter K L := by
  classical
  obtain ⟨K,S,f,D,q,e⟩ := reg
  let st : Listing S := ⟨Finset.univ.toList,by simp,inferInstance⟩
  let M := watchMonitor K st
  let _ := enumerated (bundleList M st)
  exact ⟨M.band,nd_positive (bundleRules M D) (bundleStart M q) inc
    (fun t => (remove_alternation M D q t).trans (e t))⟩

end Index
