module
public import Index.Flight
@[expose] public section
namespace Index
open Mark
open scoped Classical
variable {J : Band} {g : Board (up J)} {f : Tree Mark} {r : Tree Flags} {a : Pair J false}

theorem predict (v : Valid g f r) (S : Region (modified g f) true) :
    ∃ d : Tree Bool, ∀ u, S.dom u → S.edge u (priority g u) (d u::u) ∧
      ((g u).1 = false → (r u).H (d u) ∨
        ((r u).R (d u) ∧ S.edge u (priority g u) ((!d u)::u))) := by
  suffices ∀ u, ∃ i, S.dom u → S.edge u (priority g u) (i::u) ∧
      ((g u).1 = false → (r u).H i ∨ ((r u).R i ∧ S.edge u (priority g u) ((!i)::u))) from
    Classical.axiomOfChoice this
  intro u
  by_cases l : S.dom u
  · have m : legal (g u).1 (f u) (fun i => S.edge u (priority g u) (i::u)) := S.play u l
    cases e : (g u).1 with
    | true =>
      rw [e] at m
      obtain ⟨i,h⟩ := m
      exact ⟨i,fun _ => ⟨h,by simp⟩⟩
    | false =>
      have t := v u e
      rw [e] at m
      cases z : f u with
      | free =>
        rw [z] at m t
        obtain ⟨i,h⟩ := t.2.2
        exact ⟨i,fun _ => ⟨m i,fun _ => Or.inr ⟨h,m _⟩⟩⟩
      | stop => rw [z] at m; exact False.elim m
      | force i =>
        rw [z] at m
        exact ⟨i,fun _ => ⟨m,fun _ => Or.inl ((t.2.1 _).mpr z)⟩⟩
  · exact ⟨false,fun h => False.elim (l h)⟩

theorem forecast_build (adj : color J a.high = color J a.low+1) (v : Valid g f r)
    (w : Win (modified g f) true []) : Accept (forecast a) none (readFlags g r) := by
  obtain ⟨S,j⟩ := w
  obtain ⟨d,h⟩ := predict v S
  let D := fun x : Pos (Mode J) => S.dom x.1 ∧ Safe g d x.1 x.2
  let E := fun (x : Pos (Mode J)) c (y : Pos (Mode J)) =>
    S.edge x.1 (priority g x.1) y.1 ∧ Safe g d y.1 y.2 ∧
    (c = color J a.high ∨ (y.1 = d x.1::x.1 ∧ Flight a (priority g x.1) x.2 c y.2 ∧
      (y.2 = none → ¬ ∃ k, Ready g d x.1 k)))
  refine ⟨⟨D,E,?_,?_,?_⟩,j,by simp [Safe]⟩
  · rintro ⟨u,q⟩ ⟨l,s⟩
    obtain ⟨c,t,m,y,z⟩ := dispatch a s
    have n : Normal a (priority g u) q (exits J u (E (u,q))) (d u) :=
      ⟨c,t,m,(h u l).1,y,Or.inr ⟨rfl,m,z⟩⟩
    change (forecast a).delta q (readFlags g r u) (exits J u (E (u,q)))
    simp only [forecast,readFlags]
    split
    · exact ⟨_,n⟩
    · rename_i e
      rcases (h u l).2 (by simpa using e) with p|⟨p,b⟩
      · exact ⟨_,Or.inl ⟨p,n⟩⟩
      · exact ⟨_,Or.inr ⟨p,n,b,by simp [Safe],Or.inl rfl⟩⟩
  · exact fun _ _ _ e => ⟨S.stay _ _ _ e.1,e.2.1⟩
  · intro p c path
    have two : ∀ i, c i = color J a.low ∨ c i = color J a.high := by
      intro i
      exact (path i).2.2.elim Or.inr (fun l => flight_two l.2.1)
    apply (high_often a adj two).mpr
    by_contra no
    obtain ⟨m,b⟩ := no_often no
    let n := m+1
    let u := fun i => (p (n+i)).1
    let q := fun i => (p (n+i)).2
    have live := fun i => (path (n+i)).2.2.resolve_left (b _ (by unfold n; omega))
    have safe : ∀ i, Safe g d (u i) (q i) := by
      intro i
      have e := (path (m+i)).2.1
      rw [show m+i+1 = n+i by unfold n; omega] at e
      exact e
    have ev := S.parity u (fun i => priority g (u i)) (fun i => (path (n+i)).1)
    obtain ⟨i,_,hit⟩ := predicted_high (p := u) (c := fun i => c (n+i))
      (fun i => (live i).1) safe (fun i => (live i).2.1) (fun i => (live i).2.2) ev 0
    exact b _ (by unfold n; omega) hit

theorem mod_bound (g : Board (up J)) (f : Tree Mark) :
    Bounded (modified g f) ((up J).lo+(up J).width) := by
  intro u P S h
  have m := h (priority g u) (Nat.add_lt_add_left (g u).2.isLt _)
  simp only [modified,legal]
  split
  · exact fun ⟨i,e⟩ => ⟨i,m _ e⟩
  · cases f u with
    | free => exact fun e i => m _ (e i)
    | force i => exact m _
    | stop => exact id

theorem follow_adam (v : Valid g f r) (u : Addr) (q : Mode J)
    (P : Val (Pos (Mode J))) (Q : Val Addr)
    (e : (run (forecast a) (readFlags g r)).step (u,q) P)
    (z : ¬ (modified g f).step u (fun k y => ¬ Q k y)) :
    ∃ i c t, P c (i::u,t) ∧ Q (priority g u) (i::u) ∧
      (IsFree g f u ∨ Flight a (priority g u) q c t) := by
  let N := Normal a (priority g u) q (exits J u P)
  have ok : ∀ i, N i → Q (priority g u) (i::u) →
      ∃ i c t, P c (i::u,t) ∧ Q (priority g u) (i::u) ∧
        (IsFree g f u ∨ Flight a (priority g u) q c t) := by
    rintro i ⟨c,t,h,m⟩ p
    exact ⟨i,_,t,m,p,Or.inr h⟩
  simp only [modified,legal] at z
  simp only [run,forecast,readFlags] at e
  cases o : (g u).1 with
  | true =>
    simp only [o,ite_true] at e z
    obtain ⟨i,b⟩ := e
    exact ok i b (by by_contra h; exact z ⟨i,h⟩)
  | false =>
    simp only [o,Bool.false_eq_true,ite_false] at e z
    have t := v u o
    obtain ⟨i,h⟩ := e
    rcases h with ⟨p,b⟩|⟨p,b,m⟩
    · rw [(t.2.1 _).mp p] at z
      exact ok i b (by by_contra h; exact z h)
    · cases l : f u with
      | stop => rw [l] at t; exact False.elim (t.2.2 i p)
      | force j =>
        rw [l] at t z
        obtain rfl := (t.2.2 i).mp p
        exact ok _ b (by by_contra h; exact z h)
      | free =>
        rw [l] at z
        by_cases w : Q (priority g u) (i::u)
        · exact ok i b w
        · refine ⟨!i,_,none,m,?_,Or.inl ⟨o,l⟩⟩
          by_contra h
          apply z
          intro j
          cases i <;> cases j <;> first | exact w | exact h

theorem forecast_extract (adj : color J a.high = color J a.low+1) (v : Valid g f r)
    (check : PathCheck g f) (w : Accept (forecast a) none (readFlags g r)) :
    Win (modified g f) true [] := by
  rcases determined (mod_bound g f) [] with t|⟨S,z⟩
  · exact t
  obtain ⟨R,j⟩ := w
  let X := {x // R.dom x ∧ S.dom x.1}
  let E := fun (x : X) c (y : X) => R.edge x c y ∧ S.edge x.val.1 (priority g x.val.1) y.val.1 ∧
    (∃ i, y.val.1 = i::x.val.1) ∧
    (IsFree g f x.val.1 ∨ Flight a (priority g x.val.1) x.val.2 c y.val.2)
  have step : ∀ x, ∃ c y, E x c y := by
    intro x
    obtain ⟨i,c,t,p,l,m⟩ := follow_adam v x.val.1 x.val.2 (R.edge x) (S.edge x.val.1)
      (a := a) (R.play _ x.property.1) (S.play _ x.property.2)
    exact ⟨c,⟨_,R.stay _ _ _ p,S.stay _ _ _ l⟩,p,l,⟨i,rfl⟩,m⟩
  obtain ⟨p,c,init,path⟩ := chain E ⟨_,j,z⟩ step
  let u := fun i => (p i).val.1
  have bad := S.parity u (fun i => priority g (u i)) (fun i => (path i).2.1)
  have no : ¬ Often (fun i => IsFree g f (u i)) := fun h =>
    Bool.false_ne_true (good_unique bad (check u ⟨by simp [u,init],fun i => (path i).2.2.1⟩ h))
  obtain ⟨m,l⟩ := no_often no
  have steps : ∀ i, Flight a (priority g (u (m+i))) (p (m+i)).val.2 (c (m+i))
      (p (m+(i+1))).val.2 := fun i => (path (m+i)).2.2.2.resolve_left (l _ (by omega))
  have good := R.parity (fun i => (p i).val) c (fun i => (path i).1)
  have often := (high_often a adj (c := fun i => c (m+i)) (fun i => flight_two (steps i))).mp
    ((good_tail m).mpr good)
  have yes := word_sound (u := fun i => priority g (u (m+i))) (p := fun i => (p (m+i)).val.2)
    (w := fun i => c (m+i)) steps often
  exact False.elim (Bool.false_ne_true (good_unique ((good_tail m).mpr bad) yes))



theorem combine_queries {I : Type} {Q : I → Type} (B : ∀ i, Test J (Input J) (Q i))
    (h : ∀ i, Queries (B i)) (H : Positive (Sigma Q)) : Queries (combine B H) := by
  intro q s x y P m
  have l : ∀ z, familyStep B (s,x) P z → familyStep B (s,y) P z :=
    fun z => h z.1 _ _ _ _ _ m
  cases q with
  | none => exact H.mono _ _ l
  | some z => exact l z

-- Lemma 7.2
theorem forecasts (J : Band) (width : 3 ≤ J.width) :
    ∃ (Q : Type) (_ : Fintype Q) (B : Test J (Input J) Q) (q : Q), Queries B ∧
      ∀ (g : Board (up J)) f r, Valid g f r → (Accept B q (readFlags g r) ↔ F g f) := by
  obtain ⟨a,adj⟩ := adjacent_pair width false
  obtain ⟨c,co⟩ := adjacent_pair width true
  let Q : Bool → Type := fun b => if b then Phase J else Mode J
  let B : ∀ b, Test J (Input J) (Q b) := fun b =>
    Bool.rec (motive := fun i => Test J (Input J) (Q i)) (forecast a) (guardTest c) b
  have fin : ∀ i, Fintype (Q i) := by
    intro i; cases i <;> simp [Q,Phase,Mode] <;> infer_instance
  let H : Positive (Sigma Q) := ⟨fun P => P ⟨true,none⟩ ∧ P ⟨false,none⟩,
    fun _ _ l h => ⟨l _ h.1,l _ h.2⟩⟩
  have query : ∀ i, Queries (B i) := by
    intro i
    cases i
    · exact forecast_positive a
    · exact guard_positive c
  refine ⟨SumQ Q,inferInstance,combine B H,none,combine_queries B query H,?_⟩
  intro g f r v
  rw [combine_exact]
  change (Accept (guardTest c) none (readFlags g r) ∧ Accept (forecast a) none (readFlags g r)) ↔ _
  rw [path_test co v]
  exact ⟨fun h => ⟨h.1,forecast_extract adj v h.1 h.2⟩,
    fun h => ⟨h.1,forecast_build adj v h.2⟩⟩

end Index
