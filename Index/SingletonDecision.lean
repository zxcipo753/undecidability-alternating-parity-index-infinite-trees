module
public import Index.Closure
@[expose] public section
namespace Index
namespace PrefixTopology
variable {J : Band} {A Q : Type} {B : Test J A Q} {L : Tree A → Prop}
set_option maxHeartbeats 1000000

def prune_table {D : NPTA J A Q} (al : Listing A) (st : Listing Q)
    (read : Q → A → Color J → (Bool → Q) → Bool)
    (exactly : ∀ q a k f, read q a k f = true ↔ D q a k f)
    {K : Band} (c : Color K) : BoolTable (pruned D K c) where
  read q a w := ndNonempty al st J read q && (List.finRange J.width).any fun k =>
    st.states.any fun l => st.states.any fun r =>
      read q a k (fun i => if i then r else l) && w (false,l,c) && w (true,r,c)
  spec q a w := by
    simp only [pruned,Bool.and_eq_true,nd_nonempty_exact al st read exactly,
      List.any_eq_true,exactly,nondet_run]
    apply and_congr Iff.rfl
    constructor
    · rintro ⟨k,_,l,_,r,_,⟨h,p⟩,u⟩
      refine ⟨k,_,h,?_⟩
      rintro (_|_)
      · exact p
      · exact u
    · rintro ⟨k,f,h,p⟩
      have e : (fun i : Bool => if i then f true else f false) = f := by
        funext i; cases i <;> rfl
      exact ⟨k,List.mem_finRange _,f false,st.all _,f true,st.all _,⟨by rwa [e],p false⟩,p true⟩

def closeTable (al : Listing A) (x : Presentation L) (k : ℕ) (e : EvenP k = true) :
    Presentation (closure L) := by
  let _ := x.states.eq
  let M := watchMonitor x.band x.states
  let st := bundleList M x.states
  let _ := enumerated st
  let c := base (singleBand k)
  let D := bundleRules M x.test
  refine ⟨singleBand k,_,st,pruned D _ c,
    prune_table al st _ (bundle_read M x.states x.table) c,bundleStart M x.start,fun t => ?_⟩
  have eq : Accept (nondetTest D) (bundleStart M x.start) = L :=
    funext fun u => propext ((nondet_run _ _ _).trans
      ((remove_alternation M x.test x.start u).trans (x.spec u)))
  exact (prune_exact D (c := c) e _ _).trans (by rw [eq])

def closedTest (al : Listing A) (x : Presentation L) :=
  sameLanguage al x (closeTable al x 0 rfl)

theorem closed_test (al : Listing A) (x : Presentation L) :
    closedTest al x = true ↔ Closed L := by
  rw [closedTest,same_language]
  exact ⟨fun h t => (h t).mpr,fun h t => ⟨extends_self t,h t⟩⟩

def openTest (al : Listing A) (x : Presentation L) := closedTest al (negatePresentation x)

theorem open_test (al : Listing A) (x : Presentation L) :
    openTest al x = true ↔ OpenSet L := closed_test _ _

def Single (k : ℕ) (L : Tree A → Prop) :=
  ∃ (Q : Type) (_ : Fintype Q) (B : Test (singleBand k) A Q) (q : Q),
    Supports B [base (singleBand k)] ∧ ∀ t, Accept B q t ↔ L t

theorem single_even {k : ℕ} (ev : EvenP k = true) :
    Single k L ↔ Regular L ∧ Closed L := by
  classical
  constructor
  · rintro ⟨Q,f,B,q,s,h⟩
    refine ⟨⟨_,Q,f,B,q,h⟩,?_⟩
    rw [← funext (fun t => propext (h t))]
    exact even_closed (B := B) (c := base (singleBand k)) ev s q
  · rintro ⟨⟨K,Q,f,B,q,h⟩,a⟩
    let st : Listing Q := ⟨Finset.univ.toList,by simp,inferInstance⟩
    let M := watchMonitor K st
    let D := bundleRules M B
    let _ := enumerated (bundleList M st)
    let c := base (singleBand k)
    let p := bundleStart M q
    have eq : Accept (nondetTest D) p = L :=
      funext fun u => propext ((nondet_run _ _ _).trans ((remove_alternation M B q u).trans (h u)))
    refine ⟨_,inferInstance,pruned D _ c,p,prune_support _ _,fun t => ?_⟩
    rw [prune_exact D (c := c) ev,eq]
    exact ⟨a t,extends_self t⟩

theorem single_dual {k j : ℕ} (e : EvenP (k+1) = EvenP j) (a : Single k L) :
    Single j (fun t => ¬ L t) := by
  obtain ⟨Q,f,B,q,s,h⟩ := a
  let c := base (singleBand k)
  let u := fun _ : Color (up (singleBand k)) => base (singleBand j)
  have g : Supports (dualTest B) [c] :=
    fun _ _ _ _ r n y => n (s _ _ _ _ (fun w v x t => x (r w v t)) y)
  have m : Renames (J := up (singleBand k)) (K := singleBand j) [c] u := by
    refine ⟨fun i l => ?_,fun _ _ _ _ _ => le_rfl⟩
    rw [List.mem_singleton.mp l]
    exact e.symm
  refine ⟨_,f,widen (dualTest B) u,q,fun _ _ _ _ r =>
    (dualTest B).mono _ _ _ _ (fun _ => r _ (by simp [u])),fun t => ?_⟩
  exact (rename_index g m t q).trans ((negative_exact B q t).trans (not_congr (h t)))

theorem single_odd {k : ℕ} (ev : EvenP k = false) :
    Single k L ↔ Regular L ∧ OpenSet L := by
  have h : EvenP (k+1) = true := by rw [parity_succ,ev]; rfl
  constructor
  · intro v
    have t := (single_even h).mp (single_dual rfl v)
    obtain ⟨Q,f,B,q,_,s⟩ := v
    exact ⟨⟨_,Q,f,B,q,s⟩,t.2⟩
  · rintro ⟨r,w⟩
    have y := (single_even h).mpr ⟨regular_not r,w⟩
    have e : EvenP (k+1+1) = EvenP k := by rw [parity_succ,h,ev]; rfl
    simpa using single_dual e y

def singletonTest (al : Listing A) (x : Presentation L) (k : ℕ) :=
  if EvenP k then closedTest al x else openTest al x

theorem singleton_test (al : Listing A) (x : Presentation L) (k : ℕ) :
    singletonTest al x k = true ↔ Single k L := by
  have r := presentable.mp (show Nonempty (Presentation L) from ⟨x⟩)
  cases e : EvenP k
  · simp only [singletonTest,e,Bool.false_eq_true,ite_false,open_test,single_odd e,and_iff_right r]
  · simp only [singletonTest,e,ite_true,closed_test,single_even e,and_iff_right r]

end PrefixTopology
end Index
