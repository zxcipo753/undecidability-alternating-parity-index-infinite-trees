module
public import Index.SerialTerm
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

variable {K : Band}
def slender (B : Test K A Q) :=
  ∀ q a P, B.delta q a P → ∃ z, P z ∧ ∀ T, T z → B.delta q a T

theorem slim_fixed (a : Pair K false) (g : A → Letter (up K)) (d : A → Bool) :
    slender (pull (forecast a) (fun y => (g y,fixedFlags (d y)))) := by
  intro q y P h
  simp only [pull,forecast,fixedFlags] at h ⊢
  split at h
  · rename_i u
    obtain ⟨i,c,t,e,z⟩ := h
    exact ⟨_,z,fun T v => by rw [ite_eq_left u]; exact ⟨i,c,t,e,v⟩⟩
  · rename_i u
    obtain ⟨i,w⟩ := h
    have p := w.elim id (fun r => ⟨r.1,r.2.1⟩)
    obtain ⟨s,c,t,e,z⟩ := p
    exact ⟨_,z,fun T v => by rw [ite_eq_right u]; exact ⟨i,Or.inl ⟨s,c,t,e,v⟩⟩⟩

theorem slim_rename {B : Test J A Q} (h : slender B) (f : Color J → Color K) :
    slender (widen B f) := by
  intro q a P u
  obtain ⟨z,p,v⟩ := h q a (fun w => P (w.1,w.2.1,f w.2.2)) u
  exact ⟨_,p,fun T t => v (fun w => T (w.1,w.2.1,f w.2.2)) t⟩

theorem slim_dual {B : Test J A Q} (h : slender B) : slender (dualTest (dualTest B)) := by
  intro q a P u
  simp only [dualTest,not_not] at u ⊢
  exact h q a P u

theorem two_slim {B : Test J A Q} {l : List (Color J)} (s : Supports B l)
    (o : l.Pairwise (· < ·)) (short : l.length < K.width)
    {b : Bool} (lin : if b then slender B else slender (dualTest B))
    (q : Q) :
    ∃ C : Test K A Q, (if b then slender C else slender (dualTest C)) ∧
      ∀ t, Accept C q t ↔ Accept B q t := by
  obtain ⟨f,h⟩ : ∃ f : Color J → Color K, Renames l f := by
    rcases start_parity J l K.lo with v|v
    · exact fit_rename _ o _ v le_rfl (by omega)
    · exact fit_rename _ o _ v (by omega) (by omega)
  refine ⟨_,?_,fun t => rename_index s h t q⟩
  cases b
  · exact slim_rename (B := dualTest B) lin (K := up K) f
  · exact slim_rename (B := B) lin f

-- For either sign we first produce the existential (one-path) test.
theorem slim_path (high : 3 ≤ J.width) (b : Bool) :
    ∃ (Y : Type) (_ : Fintype Y) (B : Test (if b then up J else J) (Marked J) Y)
      (q : Y) (l : List (Color (if b then up J else J))),
      slender B ∧ Supports B l ∧ l.Pairwise (· < ·) ∧ l.length = 2 ∧
      ∀ g d, Accept B q (withMarks g d) ↔ (result b g d ↔ b = false) := by
  cases b
  · obtain ⟨a,h⟩ := adjacent_pair high false
    let f := fun z : Marked J => (z.1,fixedFlags z.2)
    have p : a.low < a.high := Nat.lt_of_add_lt_add_left a.lt
    refine ⟨_,inferInstance,pull (forecast a) f,none,[a.low,a.high],
      slim_fixed a Prod.fst Prod.snd,fun q z => forecast_support a q (f z),
      by simp [p],rfl,fun g d => ?_⟩
    exact (fixed_forecast a h g d).trans (by simp)
  · obtain ⟨a,h⟩ := adjacent_pair (J := up J) high false
    let f := fun z : Marked J => (((!z.1.1,z.1.2) : Letter (up (up J))),fixedFlags z.2)
    have p : a.low < a.high := Nat.lt_of_add_lt_add_left a.lt
    refine ⟨_,inferInstance,pull (forecast a) f,none,[a.low,a.high],
      slim_fixed a (fun z : Marked J => (!z.1.1,z.1.2)) Prod.snd,fun q z => forecast_support a q (f z),
      by simp [p],rfl,fun g d => ?_⟩
    exact (fixed_forecast a h (dualGame g) d).trans ((restricted_flip g d).trans (by simp))


structure Guide (J : Band) (b i : Bool) where
  State : Type
  fin : Fintype State
  B : Test J (Marked J) State
  q : State
  thin : if i = !b then slender B else slender (dualTest B)
  ok : ∀ g d, Accept B q (withMarks g d) ↔ (result b g d ↔ i = true)

theorem guide_exists (width : 3 ≤ J.width) (b i : Bool) : Nonempty (Guide J b i) := by
  obtain ⟨Y,f,B,q,l,lin,s,o,k,t⟩ := slim_path width b
  have small : l.length < J.width := by omega
  by_cases z : i = !b
  · obtain ⟨C,r,a⟩ := two_slim s o small (b := true) lin q
    exact ⟨⟨_,f,C,q,by rw [ite_eq_left z]; exact r,fun g d =>
      (a _).trans ((t g d).trans (by simp [z]))⟩⟩
  · have same : i = b := by cases i <;> cases b <;> simp_all
    have ds : Supports (dualTest B) l := fun x a _ _ h n e =>
      n (s x a _ _ (fun w e y v => y (h w e v)) e)
    obtain ⟨C,r,a⟩ := two_slim ds o small (b := false) (slim_dual lin) q
    refine ⟨⟨_,f,C,q,by rw [ite_eq_right z]; exact r,fun g d =>
      (a _).trans ((negative_exact B q _).trans ((not_congr (t g d)).trans ?_))⟩⟩
    cases b <;> simp [same]

abbrev Stage (Q : Type) := Option Bool × Q
abbrev Offers (J : Band) := Letter (up J) × (Bool → Prop)

def padded (B : Test J (Marked J) Q) : Test J (Offers J) (Stage Q) where
  delta z a P := match z.1 with
    | none => ∃ i, a.2 i ∧ B.delta z.2 (a.1,i) fun w =>
        P (false,(some w.1,w.2.1),w.2.2)
    | some d => P (d,(none,z.2),base J)
  mono z a _ _ h := by
    cases z.1
    · exact fun ⟨i,r,t⟩ => ⟨i,r,B.mono _ _ _ _ (fun _ => h _) t⟩
    · exact h _

theorem padded_linear {B : Test J (Marked J) Q} (h : slender B) :
    LinearDirections (padded B) := by
  rintro ⟨_|d,q⟩ a P t
  · obtain ⟨i,v,u⟩ := t
    obtain ⟨w,p,r⟩ := h q (a.1,i) (fun w => P (false,(some w.1,w.2.1),w.2.2)) u
    exact ⟨fun _ => ((some w.1,w.2.1),w.2.2),i,v,r _ ⟨p,rfl⟩⟩
  · exact ⟨fun _ => ((none,q),base J),t,rfl⟩

def locked (B : Test J (Marked J) Q) := pull (padded B)
  (fun a : Offers J => (a.1,fun i => a.2 i ∧ SingletonAt a.2))

theorem locked_linear {B : Test J (Marked J) Q} (h : slender (dualTest B)) :
    LinearDirections (dualTest (locked B)) := by
  rintro ⟨_|d,q⟩ a P t
  · by_cases ne : ∃ i, a.2 i ∧ SingletonAt a.2
    · obtain ⟨i,v,s⟩ := ne
      have u : (dualTest B).delta q (a.1,i)
          (fun w => P (false,(some w.1,w.2.1),w.2.2)) :=
        fun n => t ⟨i,⟨v,s⟩,n⟩
      obtain ⟨w,p,r⟩ := h _ _ _ u
      refine ⟨fun _ => ((some w.1,w.2.1),w.2.2),?_⟩
      rintro ⟨j,⟨l,_⟩,g⟩
      obtain rfl := s j i l v
      exact r (fun z => P (false,(some z.1,z.2.1),z.2.2) ∧
        ((some w.1,w.2.1),w.2.2) = ((some z.1,z.2.1),z.2.2)) ⟨p,rfl⟩ g
    · exact ⟨fun _ => ((none,q),base J),fun ⟨i,g,_⟩ => ne ⟨i,g⟩⟩
  · exact ⟨fun _ => ((none,q),base J),fun n => t (fun z => n ⟨z,rfl⟩)⟩

def allLayout (A : Type) : Layout (Tree A) A :=
  ⟨fun t => t [],fun t => t [false],fun t => subtree t [true]⟩

theorem all_encode (t : Tree A) :
    encode (allLayout A) (fun u => subtree t (slot u)) = t := by
  let s := encode (allLayout A) (fun u => subtree t (slot u))
  suffices ∀ w u, s (List.reverse w ++ slot u) = t (List.reverse w ++ slot u) by
    funext z
    simpa [slot] using this z.reverse []
  intro w
  induction w using List.twoStepInduction with
  | nil => exact fun u => encode_head _ _ _
  | singleton d =>
    intro u
    cases d
    · exact encode_mid _ _ u
    · exact congrFun (encode_side (allLayout A) (fun u => subtree t (slot u)) u) []
  | cons_cons d i w ih _ =>
    intro u
    cases d
    · simpa [slot] using ih (i::u)
    · simpa [subtree,s,allLayout] using congrFun
        (encode_side (allLayout A) (fun u => subtree t (slot u)) u) (i::w).reverse

theorem padded_tree (B : Test J (Marked J) Q) (q : Q) (t : Tree (Offers J))
    (d : Tree Bool) (h : ∀ u i, (t (slot u)).2 i ↔ i = d u) :
    Accept (padded B) (none,q) t ↔
      Accept B q (withMarks (fun u => (t (slot u)).1) d) := by
  conv => lhs; rw [← all_encode t,← collapse_exact]
  let f := fun z : Pos Q => (z.1,((none : Option Bool),z.2))
  apply embed (run_bound B _) f (by rintro ⟨_,_⟩ ⟨_,_⟩; simp [f]) _ ([],q)
  rintro ⟨u,y⟩ P
  have bot : ∀ c : Color J, max c (base J) = c :=
    fun c => max_eq_left (show (base J).val ≤ c.val from Nat.zero_le _)
  change B.delta y ((t (slot u)).1,d u) (fun z =>
    P (color J z.2.2) (z.1::u,(none,z.2.1))) ↔
    ∃ i, (t (slot u)).2 i ∧ B.delta y ((t (slot u)).1,i) (fun z =>
      P (color J (max z.2.2 (base J))) (z.1::u,(none,z.2.1)))
  simp only [h,bot,exists_eq_left]

end SerialProof
end Index
