module
public import Index.Partition
@[expose] public section
namespace Index
open scoped Classical
variable {J K : Band} {Q A : Type}

theorem two_change [Fintype Q] {b : Bool} (a : Pair K b)
    (adj : color K a.high = color K a.low+1) (width : 3 ≤ J.width)
    (B : Test K A Q) (q : Q) (s : Supports B [a.low,a.high]) :
    Recognizes J (Accept B q) := by
  obtain ⟨d,j⟩ := adjacent_pair width b
  let f := fun i : Color K => if i = a.low then d.low else d.high
  have diff : a.high ≠ a.low := fun e => a.lt.ne (congrArg (color K) e.symm)
  have ren : Renames [a.low,a.high] f := by
    constructor
    · intro i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · simp [f,a.sign,d.sign]
      · simp only [f,ite_eq_right diff,high_sign a adj,high_sign d j]
    · intro i h k u le
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h u
      rcases h with rfl|rfl <;> rcases u with rfl|rfl
      · exact le_rfl
      · simpa only [f,ite_true,ite_eq_right diff] using d.lt.le
      · exact False.elim (Nat.not_le.mpr a.lt le)
      · exact le_rfl
  exact ⟨_,inferInstance,widen B f,q,fun t => rename_index s ren t q⟩

theorem both_change [Fintype Q] {b : Bool} (a : Pair K b)
    (adj : color K a.high = color K a.low+1) (width : 3 ≤ J.width)
    (B : Test K A Q) (q : Q) (s : Supports B [a.low,a.high]) :
    Recognizes J (Accept B q) ∧ Recognizes J (fun t => ¬ Accept B q t) := by
  refine ⟨two_change a adj width B q s,?_⟩
  have shift : ∀ k : Color K, color (up K) k = color K k + 1 := by
    intro k; simp [color,up,Nat.add_right_comm]
  let p : Pair (up K) (!b) := ⟨a.low,a.high,by rw [shift,shift]; omega,
    by rw [shift,parity_succ,a.sign]⟩
  have next : color (up K) p.high = color (up K) p.low+1 := by
    change color (up K) a.high = color (up K) a.low+1
    rw [shift,shift,adj]
  have supp : Supports (dualTest B) [p.low,p.high] :=
    fun x u _ _ h n e => n (s x u _ _ (fun z l y w => y (h z l w)) e)
  apply iff_language (two_change p next width (dualTest B) q supp)
  intro t
  exact ⟨fun x y => excludes x (dual_move y),fun m =>
    dual_move ((determined (run_bound B t) ([],q)).resolve_left m)⟩

theorem forecast_support (a : Pair J false) :
    Supports (forecast a) [a.low,a.high] := by
  intro q u P S h
  have n : ∀ i, Normal a (level J u.1.2) q P i → Normal a (level J u.1.2) q S i := by
    rintro i ⟨c,t,e,z⟩
    refine ⟨c,t,e,h _ ?_ z⟩
    change c ∈ [a.low,a.high]
    have k := flight_two e
    simp only [color,Nat.add_left_cancel_iff,Fin.val_inj] at k
    simpa using k
  simp only [forecast]
  split
  · exact fun ⟨i,e⟩ => ⟨i,n i e⟩
  · rintro ⟨i,⟨l,e⟩|⟨l,e,v⟩⟩
    · exact ⟨i,Or.inl ⟨l,n i e⟩⟩
    · exact ⟨i,Or.inr ⟨l,n i e,h _ (by simp) v⟩⟩

abbrev Marked (J : Band) := Letter (up J) × Bool
def withMarks (g : Board (up J)) (d : Tree Bool) : Tree (Marked J) := fun u => (g u,d u)
def fixedFlags (i : Bool) : Flags := ⟨True,fun j => j = i,fun j => j = i⟩

theorem fixed_forecast (a : Pair J false) (adj : color J a.high = color J a.low+1)
    (g : Board (up J)) (d : Tree Bool) :
    Accept (forecast a) none (readFlags g (fixedFlags ∘ d)) ↔ result false g d := by
  let f := Mark.force ∘ d
  have v : Valid g f (fixedFlags ∘ d) := by
    intro u _
    simp [Table,f,fixedFlags]
  have path : PathCheck g f := by
    intro p _ many
    obtain ⟨_,_,_,bad⟩ := many 0
    contradiction
  have eq : modified g f = restricted g false d := by
    unfold modified restricted
    congr 1
    funext u P
    cases e : (g u).1 <;> simp [e,board,chooseAt,legal,Adam,f]
  unfold result
  rw [← eq]
  exact ⟨forecast_extract adj v path,forecast_build adj v⟩

theorem restricted_dual {g : Board J} {d : Tree Bool} {b : Bool}
    (h : Win (restricted g true d) b []) :
    Win (restricted (dualGame g) false d) (!b) [] := by
  obtain ⟨R,r⟩ := h
  let E := fun u k v => ∃ j, k = j+1 ∧ R.edge u j v
  refine ⟨⟨R.dom,E,?_,?_,?_⟩,r⟩
  · intro u e
    have m := R.play u e
    have shift : ∀ y, E u (color (up J) (g u).2) y ↔ R.edge u (color J (g u).2) y := by
      intro y
      rw [show color (up J) (g u).2 = color J (g u).2+1 by simp [color,up,Nat.add_right_comm]]
      simp [E]
    cases b <;> cases k : (g u).1 <;>
      simp [Move,restricted,dualGame,board,chooseAt,k,shift] at m ⊢ <;> tauto
  · rintro _ _ _ ⟨_,_,e⟩
    exact R.stay _ _ _ e
  · intro p c t
    choose k h z using t
    rw [funext h]
    exact shift_good (R.parity p k z)

theorem restricted_flip (g : Board J) (d : Tree Bool) :
    result false (dualGame g) d ↔ ¬ result true g d := by
  have cap : Bounded (restricted g true d) (J.lo+J.width) := by
    intro u P S h
    simp only [restricted]
    split
    · exact h _ (Nat.add_lt_add_left (g u).2.isLt _) _
    · exact board_bound g u P S h
  exact ⟨fun x y => excludes x (restricted_dual y),
    fun n => restricted_dual ((determined cap []).resolve_left n)⟩

theorem precompose {X : Type} {L : Tree A → Prop} (h : Recognizes J L) (f : X → A) :
    Recognizes J (fun t => L (f ∘ t)) := by
  obtain ⟨Q,fin,B,q,e⟩ := h
  exact ⟨_,inferInstance,pull B f,q,fun t => e (f ∘ t)⟩

theorem marked_tests (width : 3 ≤ J.width) (b v : Bool) :
    ∃ (Q : Type) (_ : Fintype Q) (B : Test J (Marked J) Q) (q : Q),
      ∀ g d, Accept B q (withMarks g d) ↔ (result b g d ↔ v = true) := by
  cases b
  · obtain ⟨a,adj⟩ := adjacent_pair width false
    obtain ⟨h,k⟩ := both_change a adj width _ none (forecast_support a)
    let f := fun z : Marked J => (z.1,fixedFlags z.2)
    cases v
    · obtain ⟨Q,fin,B,q,e⟩ := precompose k f
      exact ⟨_,fin,B,q,fun g d => (e _).trans ((not_congr (fixed_forecast a adj g d)).trans
        (by simp))⟩
    · obtain ⟨Q,fin,B,q,e⟩ := precompose h f
      exact ⟨_,fin,B,q,fun g d => (e _).trans ((fixed_forecast a adj g d).trans (by simp))⟩
  · obtain ⟨a,adj⟩ := adjacent_pair (J := up J) width false
    obtain ⟨h,k⟩ := both_change a adj width _ none (forecast_support a)
    let f := fun z : Marked J => (((!z.1.1,z.1.2) : Letter (up (up J))),fixedFlags z.2)
    have w := fun (g : Board (up J)) d =>
      (fixed_forecast a adj (dualGame g) d).trans (restricted_flip g d)
    cases v
    · obtain ⟨Q,fin,B,q,e⟩ := precompose h f
      exact ⟨_,fin,B,q,fun g d => (e _).trans ((w g d).trans (by simp))⟩
    · obtain ⟨Q,fin,B,q,e⟩ := precompose k f
      exact ⟨_,fin,B,q,fun g d => (e _).trans ((not_congr (w g d)).trans (by simp))⟩

end Index
