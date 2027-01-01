module
public import Index.SerialAdvice
public import Index.CertificateTest
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Mark
set_option maxHeartbeats 1000000
variable {J : Band} {X A Q D : Type} {e : Edges X}

variable {K : Band}
variable {a : Pair J true} {B : Test K A Q} {letter : D → A}
    {row : D → Advice K Q} {x : X} {t : X → D} {q : Q}

theorem check_serial_trace (reach : ∀ y, ∃ u, endpoints e u x y) (adj : color J a.high = color J a.low+1)
    (init : (row (t x) q).1)
    (h : Win (choiceGame false e t (traceTest B letter row a)) true (x,none)) :
    common e x (letter ∘ t) B q (row ∘ t) := by
  obtain ⟨R,r⟩ := h
  have atPath : ∀ a y, endpoints e a x y → R.dom (y,none) := by
    intro a
    induction a with
    | nil => intro y h; change y = x at h; subst y; exact r
    | cons i u0 ih =>
      rintro y ⟨u,h,g⟩
      have p : (choiceGame false e t (traceTest B letter row a)).step (u,none) (R.edge (u,none)) := R.play _ (ih u h)
      exact R.stay _ _ _ ((p.1 rfl).2.1 i y g)
  have active := fun y => atPath _ y (Classical.choose_spec (reach y))
  have act := fun u => (show (choiceGame false e t (traceTest B letter row a)).step (u,none) (R.edge (u,none))
    from R.play _ (active u))
  refine ⟨init,fun x => ((act x.1).1 rfl).1 x.2,?_,?_⟩
  · rintro x _ ⟨y,s⟩ ⟨m,w,h,rfl,g,r⟩
    change s = w.2.1 at r
    subst s
    have z := R.stay _ _ _ (((act x.1).1 rfl).2.2 x.2 m w h y g)
    have l : (choiceGame false e t (traceTest B letter row a)).step
        (y,some (w.2.1,w.2.2)) (R.edge (y,some (w.2.1,w.2.2))) := R.play _ z
    exact l.2.2 _ _ rfl
  · intro p c path
    choose w ok using fun i => (path i).2
    have bd : ∀ i, c i ≤ K.lo+K.width := by
      intro i; rw [(ok i).2.1]
      exact Nat.add_le_add_left (w i).2.2.isLt.le _
    obtain ⟨v,pk⟩ := peak_exists bd
    by_cases even : EvenP v = true
    · exact ⟨v,pk,even⟩
    obtain ⟨⟨n,le⟩,hit⟩ := pk
    obtain ⟨j,_,eq⟩ := hit n
    let k := (w j).2.2
    have kv : color K k = v := (ok j).2.1.symm.trans eq
    have odd : EvenP (color K k) = false := by rw [kv]; simpa using even
    let z := fun i => ((p i).1,(some ((p i).2,k) : Watch K Q))
    let col := fun i => color J (marked a (w i).2.2 k)
    have step : ∀ i ≥ n, ∀ x, R.dom ((p i).1,x) → (x = none ∨ x = some ((p i).2,k)) →
        R.edge ((p i).1,x) (col i) (z (i+1)) := by
      intro i l x d u
      have e : (choiceGame false e t (traceTest B letter row a)).step ((p i).1,x) (R.edge ((p i).1,x)) :=
        R.play _ d
      have b : color K (w i).2.2 ≤ color K k := by rw [← (ok i).2.1,kv]; exact le i l
      unfold z
      rw [(ok i).2.2.2]
      exact e.2.1 (p i).2 k u odd (path i).1 (w i) (ok i).1 b _ (ok i).2.2.1
    have dom : ∀ i ≥ n+1, R.dom (z i) := by
      intro i l
      induction i,l using Nat.le_induction with
      | base => exact R.stay _ _ _ (step n le_rfl none (active _) (Or.inl rfl))
      | succ i l ih => exact R.stay _ _ _ (step i (by omega) _ ih (Or.inr rfl))
    let m := n+1
    have good := R.parity (fun i => z (m+i)) (fun i => col (m+i))
      (fun i => step (m+i) (by unfold m; omega) _ (dom _ (by unfold m; omega)) (Or.inr rfl))
    have two : ∀ i, col i = color J a.low ∨ col i = color J a.high := by
      intro i; unfold col marked; split <;> simp
    have inf : Often (fun i => col i = color J a.high) := by
      intro i
      obtain ⟨b,l,e⟩ := hit i
      have t' := (ok b).2.1.symm.trans (e.trans kv.symm)
      exact ⟨b,l,by simp [col,marked,t']⟩
    exact False.elim (Bool.false_ne_true
      (good_unique ((high_often a adj two).mpr inf) ((good_tail m).mp good)))

def traceEdgeAll (e : Edges X) (a : Pair J true) (w : X → Advice K Q) (x : X × Watch K Q)
    (c : ℕ) (y : X × Watch K Q) :=
  (x.2 = none ∧ c = color J a.low ∧
    (y.2 = none ∨ ∃ r k, y.2 = some (r,k) ∧ active w (y.1,r))) ∨
  ∃ r k s l, (x.2 = none ∨ x.2 = some (r,k)) ∧ EvenP (color K k) = false ∧
    y.2 = some (s,k) ∧ followAll e w (x.1,r) (color K l) (y.1,s) ∧
    color K l ≤ color K k ∧ c = color J (marked a l k)

theorem serial_parity {w : X → Advice K Q}
    (win : ∀ (p : ℕ → X × Q) c, (∀ i, followAll e w (p i) (c i) (p (i+1))) → Good true c)
    (p : ℕ → X × Watch K Q) (c : ℕ → ℕ) (path : ∀ i, traceEdgeAll e a w (p i) (c i) (p (i+1))) :
    Good true c := by
  by_cases hit : ∃ n r k, (p n).2 = some (r,k)
  · obtain ⟨n,r,k,start⟩ := hit
    have next : ∀ i r, (p i).2 = some (r,k) →
        ∃ s l, (p (i+1)).2 = some (s,k) ∧ EvenP (color K k) = false ∧
          followAll e w ((p i).1,r) (color K l) ((p (i+1)).1,s) ∧
          color K l ≤ color K k ∧ c i = color J (marked a l k) := by
      intro i x h
      rcases path i with ⟨l,_⟩|⟨r',k',s,l,o,t,y,f,z⟩
      · rw [h] at l; contradiction
      · have e := o.resolve_left (by simp [h])
        rw [h] at e
        cases e
        exact ⟨s,l,y,t,f,z⟩
    have tail : ∀ i, ∃ x, (p (n+i)).2 = some (x,k) := by
      intro i
      induction i with
      | zero => exact ⟨_,start⟩
      | succ i ih =>
        obtain ⟨x,h⟩ := ih
        obtain ⟨y,_,l,_⟩ := next _ _ h
        exact ⟨y,l⟩
    choose q h using tail
    have steps : ∀ i, ∃ l, EvenP (color K k) = false ∧
        followAll e w ((p (n+i)).1,q i) (color K l) ((p (n+(i+1))).1,q (i+1)) ∧
        color K l ≤ color K k ∧ c (n+i) = color J (marked a l k) := by
      intro i
      obtain ⟨y,l,e,t,f,z⟩ := next _ _ (h i)
      have eq : q (i+1) = y := congrArg Prod.fst (Option.some.inj ((h (i+1)).symm.trans e))
      rw [eq]
      exact ⟨l,t,f,z⟩
    choose l z using steps
    have good := win (fun i => ((p (n+i)).1,q i)) (fun i => color K (l i)) (fun i => (z i).2.1)
    have no : ¬ Often (fun i => color K (l i) = color K k) := fun m =>
      Bool.false_ne_true (good_unique (u := fun i => color K (l i))
        ⟨_,⟨⟨0,fun i _ => (z i).2.2.1⟩,m⟩,(z 0).1⟩ good)
    obtain ⟨m,d⟩ := no_often no
    apply (good_tail (n+m)).mp
    have eq : ∀ i, c (n+m+i) = color J a.low := by
      intro i
      rw [Nat.add_assoc,(z (m+i)).2.2.2,marked,ite_eq_right (d _ (by omega))]
    exact ⟨_,⟨⟨0,fun i _ => (eq i).le⟩,fun i => ⟨i,le_rfl,eq i⟩⟩,a.sign⟩
  · have eq : ∀ i, c i = color J a.low := by
      intro i
      rcases path i with ⟨_,e,_⟩|⟨_,_,_,_,_,_,y,_⟩
      · exact e
      · exact False.elim (hit ⟨_,_,_,y⟩)
    exact ⟨_,⟨⟨0,fun i _ => (eq i).le⟩,fun i => ⟨i,le_rfl,eq i⟩⟩,a.sign⟩



theorem build_serial_trace (v : common e x (letter ∘ t) B q (row ∘ t)) :
    Win (choiceGame false e t (traceTest B letter row a)) true (x,none) := by
  let w := row ∘ t
  let Dm := fun x : X × Watch K Q => ∀ r k, x.2 = some (r,k) → active w (x.1,r)
  refine ⟨⟨Dm,traceEdgeAll e a w,?_,?_,serial_parity v.2.2.2⟩,by simp [Dm]⟩
  · intro x h
    refine ⟨fun n => ⟨fun r => v.2.1 (x.1,r),?_,?_⟩,?_,h⟩
    · exact fun _ _ _ => Or.inl ⟨n,rfl,Or.inl rfl⟩
    · intro r m z h y g
      have l : active w (y,z.2.1) :=
        v.2.2.1 (x.1,r) (color K z.2.2) _ ⟨m,z,h,rfl,g,rfl⟩
      exact Or.inl ⟨n,rfl,Or.inr ⟨_,_,rfl,l⟩⟩
    · intro r k p o m z h l y g
      exact Or.inr ⟨r,k,_,z.2.2,p,o,rfl,⟨m,z,h,rfl,g,rfl⟩,l,rfl⟩
  · intro x c y edge s k h
    rcases edge with ⟨_,_,n|⟨r,l,e,z⟩⟩|⟨r,l,q',i,_,_,e,f,_⟩
    · rw [n] at h; contradiction
    · rw [h] at e
      cases e
      exact z
    · rw [h] at e
      cases e
      exact v.2.2.1 _ _ _ f


theorem serial_trace_exact (reach : ∀ y, ∃ u, endpoints e u x y)
    (adj : color J a.high = color J a.low+1) :
    common e x (letter ∘ t) B q (row ∘ t) ↔
      (row (t x) q).1 ∧ Win (choiceGame false e t (traceTest B letter row a)) true (x,none) :=
  ⟨fun v => ⟨v.1, build_serial_trace v⟩,fun v => check_serial_trace reach adj v.1 v.2⟩

end SerialProof
end Index
