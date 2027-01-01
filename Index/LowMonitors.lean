module
public import Index.PositiveGap
public import Index.Marked
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
variable {J K : Band} {Q A : Type}

theorem marked_low (high : 3 ≤ J.width) (width : 3 ≤ K.width) (b v : Bool) :
    ∃ (Q : Type) (_ : Fintype Q) (B : Test K (Marked J) Q) (q : Q),
      ∀ g d, Accept B q (withMarks g d) ↔ (result b g d ↔ v = true) := by
  cases b
  · obtain ⟨a,adj⟩ := adjacent_pair high false
    obtain ⟨h,k⟩ := both_change a adj width _ none (forecast_support a)
    let f := fun z : Marked J => (z.1,fixedFlags z.2)
    cases v
    · obtain ⟨Q,fin,B,q,e⟩ := precompose k f
      exact ⟨_,fin,B,q,fun g d => (e _).trans ((not_congr (fixed_forecast a adj g d)).trans
        (by simp))⟩
    · obtain ⟨Q,fin,B,q,e⟩ := precompose h f
      exact ⟨_,fin,B,q,fun g d => (e _).trans ((fixed_forecast a adj g d).trans (by simp))⟩
  · obtain ⟨a,adj⟩ := adjacent_pair (J := up J) high false
    obtain ⟨h,k⟩ := both_change a adj width _ none (forecast_support a)
    let f := fun z : Marked J => (((!z.1.1,z.1.2) : Letter (up (up J))),fixedFlags z.2)
    have w := fun (g : Board (up J)) d =>
      (fixed_forecast a adj (dualGame g) d).trans (restricted_flip g d)
    cases v
    · obtain ⟨Q,fin,B,q,e⟩ := precompose h f
      exact ⟨_,fin,B,q,fun g d => (e _).trans ((w g d).trans (by simp))⟩
    · obtain ⟨Q,fin,B,q,e⟩ := precompose k f
      exact ⟨_,fin,B,q,fun g d => (e _).trans ((not_congr (w g d)).trans (by simp))⟩

def stepFlag (x y : Input J) := x.1 = y.1 ∧ More x.2 y.2

theorem query_two [Fintype Q] {b : Bool} (a : Pair J b)
    (width : 3 ≤ K.width) (B : Test J (Input J) Q) (q : Q)
    (s : Supports B [a.low,a.high]) (m : Queries B) :
    OrderedLanguage stepFlag K (Accept B q) := by
  have l : a.low < a.high := Nat.lt_of_add_lt_add_left a.lt
  have o : [a.low,a.high].Pairwise (· < ·) := by simp [l]
  obtain ⟨f,r⟩ : ∃ f : Color J → Color K, Renames [a.low,a.high] f := by
    rcases start_parity J [a.low,a.high] K.lo with v|v
    · exact fit_rename _ o _ v le_rfl (by simp; omega)
    · exact fit_rename _ o _ v (by omega) (by simp; omega)
  refine ⟨_,inferInstance,widen B f,q,?_,fun t => rename_index s r t q⟩
  rintro u ⟨x,i⟩ ⟨y,j⟩ ⟨e,h⟩ P
  change x = y at e
  subst y
  exact m u x i j _ h

theorem guard_support (a : Pair J true) : Supports (guardTest a) [a.low,a.high] := by
  intro q v P S h z i c t e
  exact h (i,t,c) (by cases e <;> simp) (z i c t e)

theorem forecasts_low (high : 3 ≤ J.width) (width : 3 ≤ K.width) :
    ∃ L, OrderedLanguage stepFlag K L ∧
      ∀ (g : Board (up J)) f r, Valid g f r → (L (readFlags g r) ↔ F g f) := by
  obtain ⟨a,adj⟩ := adjacent_pair high false
  obtain ⟨c,co⟩ := adjacent_pair high true
  have h := query_two a width _ none (forecast_support a) (forecast_positive a)
  have k := query_two c width _ none (guard_support c) (guard_positive c)
  refine ⟨_,ordered_and k h,?_⟩
  intro g f r v
  rw [path_test co v]
  exact ⟨fun p => ⟨p.1,forecast_extract adj v p.1 p.2⟩,
    fun p => ⟨p.1,forecast_build adj v p.2⟩⟩

end Cost
end Index
