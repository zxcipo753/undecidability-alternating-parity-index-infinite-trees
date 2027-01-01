module
public import Index.CertificateTest
@[expose] public section
namespace Index
variable {A Q : Type} {J : Band}

theorem larger_both (J : Band) : 2 ≤ J.width + 1 :=
  Nat.le_succ_of_le J.both

def larger (J : Band) : Band := ⟨J.lo,J.width+1,larger_both J⟩
def widen {K : Band} (B : Test J A Q) (f : Color J → Color K) : Test K A Q where
  delta q a P := B.delta q a (fun w => P (w.1,w.2.1,f w.2.2))
  mono _ _ _ _ h := B.mono _ _ _ _ (fun _ => h _)

theorem widen_run {K : Band} (B : Test J A Q) (f : Color J → Color K)
    (e : ∀ c, color K (f c) = color J c) (t : Tree A) :
    run (widen B f) t = run B t := by
  unfold run
  congr 1
  funext x P
  simp only [widen,exits,e]
  rfl

def dualTest (B : Test J A Q) : Test (up J) A Q where
  delta q a P := ¬ B.delta q a (fun w => ¬ P w)
  mono _ _ _ _ h n e := n (B.mono _ _ _ _ (fun z p t => p (h z t)) e)

theorem dual_move {B : Test J A Q} {t : Tree A} {b : Bool} {q : Q}
    (h : Win (run B t) b ([],q)) : Win (run (dualTest B) t) (!b) ([],q) := by
  obtain ⟨R,j⟩ := h
  let E := fun x k y => ∃ l, k = l+1 ∧ R.edge x l y
  refine ⟨⟨R.dom,E,?_,?_,?_⟩,j⟩
  · intro x p
    have eq : ∀ w : Atom J Q, exits (up J) x.1 (E x) w ↔ exits J x.1 (R.edge x) w := by
      intro w
      have e : color (up J) w.2.2 = color J w.2.2+1 := by
        simp [color,up,Nat.add_right_comm]
      simp only [exits,E,e,Nat.succ.injEq,exists_eq_left']
    have m := R.play _ p
    cases b
    · intro bad
      apply m
      apply B.mono _ _ _ _ _ bad
      exact fun w n a => n ((eq w).mpr a)
    · intro bad
      apply bad
      apply B.mono _ _ _ _ _ m
      exact fun w e n => n ((eq w).mpr e)
  · rintro _ _ _ ⟨_,_,e⟩
    exact R.stay _ _ _ e
  · intro p c path
    choose k e l using path
    rw [funext e]
    exact shift_good (R.parity p k l)

theorem complement {L : Tree A → Prop} (h : Recognizes J L) :
    Recognizes (up J) (fun t => ¬ L t) := by
  obtain ⟨Q,fin,B,q,e⟩ := h
  refine ⟨Q,fin,dualTest B,q,fun t => ⟨?_,?_⟩⟩
  · exact fun p m => excludes p (dual_move ((e t).mpr m))
  · intro m
    exact dual_move ((determined (run_bound B t) ([],q)).resolve_left (fun p => m ((e t).mp p)))

theorem widen_language {K : Band} {L : Tree A → Prop} (h : Recognizes J L)
    (f : Color J → Color K) (e : ∀ c, color K (f c) = color J c) : Recognizes K L := by
  obtain ⟨Q,fin,B,q,p⟩ := h
  refine ⟨Q,fin,widen B f,q,fun t => ?_⟩
  unfold Accept
  rw [widen_run B f e]
  exact p t

def keep (J : Band) (c : Color J) : Color (larger J) := ⟨c.val,Nat.lt_succ_of_lt c.isLt⟩
def bump (J : Band) (c : Color (up J)) : Color (larger J) := ⟨c.val+1,Nat.succ_lt_succ c.isLt⟩

theorem enlarge {L : Tree A → Prop} (h : Recognizes J L) : Recognizes (larger J) L :=
  widen_language h (keep J) (fun _ => rfl)

theorem enlarge_not {L : Tree A → Prop} (h : Recognizes J L) :
    Recognizes (larger J) (fun t => ¬ L t) :=
  widen_language (complement h) (bump J) (by intro c; simp [color,larger,up,bump]; omega)

-- Finite Boolean circuits using the smaller index as inputs need at most one new priority.
inductive Circuit (J : Band) (A : Type) : (Tree A → Prop) → Prop where
  | leaf {P} : Recognizes J P → Circuit J A P
  | neg {P} : Circuit J A P → Circuit J A (fun t => ¬ P t)
  | conj {P N} : Circuit J A P → Circuit J A N → Circuit J A (fun t => P t ∧ N t)
  | disj {P N} : Circuit J A P → Circuit J A N → Circuit J A (fun t => P t ∨ N t)

theorem boolean_bound {L : Tree A → Prop} (h : Circuit J A L) :
    Recognizes (larger J) L ∧ Recognizes (larger J) (fun t => ¬ L t) := by
  induction h with
  | leaf h => exact ⟨enlarge h,enlarge_not h⟩
  | neg _ ih => exact ⟨ih.2,iff_language ih.1 (fun _ => not_not.symm)⟩
  | conj _ _ h l => exact ⟨inter h.1 l.1,iff_language (union_test h.2 l.2) (fun _ => by tauto)⟩
  | disj _ _ h l => exact ⟨union_test h.1 l.1,iff_language (inter h.2 l.2) (fun _ => by tauto)⟩



open scoped Classical
theorem const_test (J : Band) (A : Type) (b : Prop) :
    Circuit J A (fun _ => b) := .leaf (root_letter J (fun _ => b))

theorem cases_test {P : Tree A → Prop} [DecidablePred P] {X : Type} {l r : Tree A → X}
    (h : Recognizes J P) (F : X → Prop)
    (left : Circuit J A (fun t => F (l t))) (right : Circuit J A (fun t => F (r t))) :
    Circuit J A (fun t => F (if P t then l t else r t)) := by
  have z : (fun t => F (if P t then l t else r t)) =
      fun t => (P t ∧ F (l t)) ∨ (¬ P t ∧ F (r t)) := by
    funext t
    split <;> simp_all
  rw [z]
  exact .disj (.conj (.leaf h) left) (.conj (.neg (.leaf h)) right)

variable {D : Type} [Fintype A] [Fintype D] {U : Tree A → Prop} {V : Bool → Tree A → Prop}
  {C : Certificates A D V}

theorem decoder_circuit (test : Recognizes J U) (ok : ∀ i, Recognizes J (C.correct i))
    (F : Value → Prop) : Circuit J (Letter J) (fun t => F (decoder U C t)) := by
  let p := fun t : Board J => Clash (unpack A D t)
  let d := fun t : Board J => p t ∨ BaseOK U (unpack A D t)
  let c := fun t : Board J => p t ∨ CertOK C (unpack A D t)
  let b := fun i (t : Board J) => p t ∨ Mismatch C (unpack A D t) i
  have eq : (fun t : Board J => decoder U C t) = fun t =>
      if p t then Value.top else
      if d t then
        if c t then
          if b true t then
            if b false t then .top else .letter (.force false)
          else .letter (.force true)
        else .letter .free
      else if c t then .letter .stop else .bottom := by
    funext t
    by_cases n : p t <;> simp [decoder,decode,d,c,b,p] at n ⊢ <;> simp [n]
  have h : Recognizes J p := collision_test _
  have l : Recognizes J d := base_test test
  have m : Recognizes J c := cert_test ok
  have e : ∀ i, Recognizes J (b i) := mismatch_test J C
  change Circuit J (Letter J) (fun t => F ((fun u : Board J => decoder U C u) t))
  rw [eq]
  refine cases_test h F (const_test _ _ _) ?_
  refine cases_test l F ?_ ?_
  · refine cases_test m F ?_ (const_test _ _ _)
    refine cases_test (e true) F ?_ (const_test _ _ _)
    exact cases_test (e false) F (const_test _ _ _) (const_test _ _ _)
  · exact cases_test m F (const_test _ _ _) (const_test _ _ _)

end Index
