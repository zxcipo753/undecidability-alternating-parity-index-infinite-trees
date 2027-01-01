module
public import Index.InkSlots
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

open Mark
variable {D : Type} {U : Page K X → Prop} {V : Bool → Page K X → Prop}
    (C : Certificates (Ink K X) D V)

def NoMeet (U : Page K X → Prop) (V : Bool → Page K X → Prop) :=
  ∀ u s t, U u → V false s → V true t → incl u s → incl u t → False

theorem agrees {t : Bundle K X D} {x : Page K X} {i : Bool}
    (h : best supports below t x) (c : honest C t) (n : ¬ differs C i t) :
    ∃ y, V i y ∧ incl x y := by
  obtain ⟨z,l,e⟩ := (c i).resolve_left (fun w => n (.inl w))
  exact ⟨_,C.sound _ _ e,fun u => Classical.byContradiction
    (fun a => n (.inr ⟨u,_,_,(h u).1,(l u).1,a⟩))⟩

structure Report where
  baseOK : Prop
  checks : Prop
  miss : Bool → Prop

def report (U : Page K X → Prop) (t : Bundle K X D) : Report :=
  ⟨record U t,honest C t,fun i => differs C i t⟩

def GoodReport (r : Report) := r.baseOK → r.checks → r.miss false ∨ r.miss true

theorem reports_good (h : NoMeet U V) (t : Bundle K X D) : GoodReport (report C U t) := by
  intro b c
  apply or_iff_not_imp_left.mpr
  intro n
  by_contra l
  obtain ⟨x,s,v⟩ := Or.resolve_left b (fun w => n (Or.inl w))
  obtain ⟨y,e,u⟩ := agrees C s c n
  obtain ⟨z,f,w⟩ := agrees C s c l
  exact h _ _ _ v e f u w

noncomputable def reply (r : Report) : Value :=
  if r.baseOK then
    if r.checks then
      if r.miss true then
        if r.miss false then .top else .letter (force false)
      else .letter (force true)
    else .letter free
  else if r.checks then .letter stop else .bottom

theorem extremes (r : Report) :
    (reply r ≠ .bottom ↔ r.baseOK ∨ r.checks) ∧
    (reply r = .top ↔ r.baseOK ∧ r.checks ∧ r.miss false ∧ r.miss true) := by
  unfold reply
  split_ifs <;> simp_all

def rawFlags (r : Report) : Request → Prop
  | .cert => r.checks
  | .hard i => r.baseOK ∧ r.checks ∧ r.miss (!i)
  | .predict _ => r.baseOK

def forecastsFor (r : Report) (P : Bool → Prop) : Request → Prop
  | .cert => r.checks
  | .hard i => r.baseOK ∧ r.checks ∧ r.miss (!i)
  | .predict i => r.baseOK ∧ P i

def Accurate (r : Report) (P : Bool → Prop) :=
  (r.baseOK → ¬ r.checks → ∃ i, P i) ∧
  (r.baseOK → r.checks → ∀ i, ¬ r.miss i → ∀ j, P j ↔ j = i)

theorem accurate_table {r : Report} (good : GoodReport r) {P : Bool → Prop}
    (p : Accurate r P) (m : Mark) (e : reply r = .letter m) :
    Table m (flags (forecastsFor r P)) := by
  by_cases b : r.baseOK
  · by_cases c : r.checks
    · by_cases y : r.miss true
      · by_cases z : r.miss false
        · simp [reply,b,c,y,z] at e
        · simp [reply,b,c,y,z] at e
          subst m
          simp [Table,flags,forecastsFor,b,c,y,z,p.2 b c false z]
      · have z := (good b c).resolve_right y
        simp [reply,b,c,y] at e
        subst m
        simp [Table,flags,forecastsFor,b,c,y,z,p.2 b c true y]
    · simp [reply,b,c] at e
      subst m
      simpa [Table,flags,forecastsFor,b,c] using p.1 b c
  · by_cases c : r.checks
    · simp [reply,b,c] at e
      subst m
      simp [Table,flags,forecastsFor,b,c]
    · simp [reply,b,c] at e

def plain (r : Report) (i : Bool) := ¬ r.checks ∨ r.miss (!i)
theorem plain_accurate {r : Report} (g : GoodReport r) : Accurate r (plain r) := by
  refine ⟨fun _ n => ⟨false,.inl n⟩,fun b c i n j => ?_⟩
  cases i
  · have y := (g b c).resolve_left n
    cases j <;> simp [plain,y,c,n]
  · have y := (g b c).resolve_right n
    cases j <;> simp [plain,y,c,n]

theorem direct_table {r : Report} (g : GoodReport r) {m : Mark}
    (e : reply r = .letter m) :
    Table m (adjusted (rawFlags r)) ∧ ∀ Y, allow false (rawFlags r) Y ↔ Adam m Y := by
  have k := accurate_table g (plain_accurate g) m e
  have a : adjusted (rawFlags r) = flags (forecastsFor r (plain r)) := by
    simp only [adjusted,rawFlags,flags,forecastsFor,plain]
    congr 1
    funext i
    apply propext
    tauto
  refine ⟨a.symm ▸ k,?_⟩
  intro Y
  have d : rawFlags r (.predict false) ↔ m ≠ stop := by
    change r.baseOK ↔ _
    unfold reply at e
    split_ifs at e <;> simp_all <;> subst m <;> simp
  have h : ∀ i, rawFlags r (.hard i) ↔ m = force i := k.2.1
  simp only [allow,Bool.false_eq_true,ite_false,d,h]
  cases m with
  | free => simp [Adam]
  | stop => simp [Adam]
  | force i =>
    constructor
    · rintro (⟨_,x⟩|⟨j,v,y⟩)
      · exact x i
      · exact (Mark.force.inj v).symm ▸ y
    · exact fun y => Or.inr ⟨i,rfl,y⟩

theorem ink_antisymm {a b : Ink K X} (h : below a b) (l : below b a) : a = b := by
  cases a <;> cases b <;> simp only [below] at *
  · rw [h]
  · exact congrArg Sum.inr (funext fun i => propext ⟨h i,l i⟩)

theorem grow {P : Page K X → Prop} (h : OrderedLanguage below J P)
    {x y} (e : incl x y) (p : P x) : P y := by
  obtain ⟨S,f,B,q,m,w⟩ := h
  exact (w _).mp (increasing (fun z _ => m _ _ _ (e z.1) _) ((w _).mpr p))

theorem cover_accurate {Y : Bool → Page K X → Prop}
    (tests : ∀ i, OrderedLanguage below J (Y i)) (cover : Covers U V Y) (t : Bundle K X D) :
    Accurate (report C U t) (fun i => record (Y i) t) := by
  constructor
  · rintro (z|⟨x,h,p⟩) _
    · exact ⟨true,.inl z⟩
    · obtain ⟨i,v⟩ := (cover.1 x).mp p
      exact ⟨i,.inr ⟨x,h,v⟩⟩
  · intro b c i no j
    have n : ¬ fault t := fun w => no (Or.inl w)
    obtain ⟨x,h,p⟩ := Or.resolve_left b n
    obtain ⟨y,v,l⟩ := agrees C h c no
    have eq : ∀ a, record (Y a) t → a = i := by
      intro a w
      obtain ⟨z,k,u⟩ := w.resolve_left n
      have e : z = x := funext fun r =>
        ink_antisymm ((h r).2 _ (k r).1) ((k r).2 _ (h r).1)
      subst z
      by_contra ne
      have r : a = !i := by cases a <;> cases i <;> first | rfl | contradiction
      subst a
      exact (cover.2 i y v).2 (grow (tests _) l u)
    obtain ⟨a,u⟩ := (cover.1 x).mp p
    have w : record (Y a) t := .inr ⟨_,h,u⟩
    exact ⟨eq j,fun e => ((eq a w).trans e.symm) ▸ w⟩

end Cost
end Index
