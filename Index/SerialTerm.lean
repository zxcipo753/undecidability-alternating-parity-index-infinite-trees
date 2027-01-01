module
public import Index.SerialMarked
public import Index.LoadedInk
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

-- After unfolding, each game occurrence carries its own family of
-- arguments. A family can be indexed by the history type, repeating
-- entries outside a nonempty set of endpoints.
structure Leaf (X Q A : Type) where
  e : Edges X
  full : FullEdges e
  root : X
  l : X → Block (Glyph Q A)

inductive Call (J : Band) (X Q A : Type) where
  | leaf (w : Leaf X Q A)
  | merge (f : X → Call J X Q A)
  | neg (t : Call J X Q A)
  | game (b : Bool) (F : Field J X) (f : X → Call J X Q A)

def All (P : Word Q A → Prop) : Call J X Q A → Prop
  | .leaf w => Pass false w.e w.l P w.root
  | .merge f => ∀ x, All P (f x)
  | .neg t => All P t
  | .game _ _ f => ∀ x, All P (f x)

def legalBit (S : Text Q A → Prop) (d : Word Q A) (b : Bool) :=
  (Shows S d → b = true) ∧ (Shows Errors d → b = false)

def may (Y : Word Q A → Bool → Prop) : Call J X Q A → Bool → Prop
  | .leaf w,i => Pass i w.e w.l (fun d => Y d i) w.root
  | .merge f,i => bitJoin (fun x => may Y (f x)) i
  | .neg t,i => may Y t (!i)
  | .game b F f,i => ∃ d, (∀ x, may Y (f x) (d x)) ∧ (outcome b F d ↔ i = true)

def must (M : MachineRule Q A) (S : Text Q A → Prop) (i : Bool) (t : Call J X Q A) :=
  All (Original M) t ∧ ∀ j, may (legalBit S) t j → j = i

def SingletonAt (P : Bool → Prop) := ∀ i j, P i → P j → i = j

theorem join_mono {s t : X → Bool → Prop} (h : ∀ y i, s y i → t y i) (i : Bool) :
    bitJoin s i → bitJoin t i := by
  cases i
  · exact fun v y => h y _ (v y)
  · exact fun ⟨y,v⟩ => ⟨y,h y _ v⟩

theorem every_call (t : Call J X Q A) {P R : Word Q A → Prop}
    (h : ∀ d, P d → R d) : All P t → All R t := by
  induction t with
  | leaf => exact pass_mono h
  | neg _ ih => exact ih
  | merge _ ih | game _ _ _ ih => exact fun v u => ih u (v u)

theorem may_total {Y : Word Q A → Bool → Prop}
    (h : ∀ d, Enlarged d → ∃ i, Y d i) (t : Call J X Q A)
    (v : All Enlarged t) : ∃ i, may Y t i := by
  induction t with
  | leaf w =>
    obtain ⟨s,u⟩ := pass_iff.mp v
    obtain ⟨i,a⟩ := (bit_join_preserves (fun y : Subtype (Path w.e w.l w.root) => Y y.val)
      (fun y => h _ (u _ y.property))).1
    exact ⟨i,(pass_join s Y i).mpr a⟩
  | neg _ ih =>
    obtain ⟨i,a⟩ := ih v
    exact ⟨!i,by simpa only [may,Bool.not_not]⟩
  | merge f ih => exact (bit_join_preserves _ (fun x => ih x (v x))).1
  | game b F f ih =>
    choose d a using fun x => ih x (v x)
    exact ⟨decide (outcome b F d),d,a,decide_eq_true_iff.symm⟩

variable {M : MachineRule Q A} {S P : Text Q A → Prop}

theorem original_enlarged (h : Invariant Vertex S Errors (Edge M) P)
    (t : Call J X Q A) : All (Original M) t → All Enlarged t := by
  apply every_call
  intro d o
  obtain ⟨u,z,v,_⟩ := loaded_original_support h o
  exact ⟨u,z,v⟩

theorem unique_call (h : Invariant Vertex S Errors (Edge M) P)
    (t : Call J X Q A) (v : All (Original M) t) :
    SingletonAt (may (bit P) t) ∧ ∀ i, may (bit P) t i → may (legalBit S) t i := by
  induction t with
  | leaf w =>
    obtain ⟨s,u⟩ := pass_iff.mp v
    let Y := fun d : Subtype (Path w.e w.l w.root) => bit P d.val
    have ne : ∀ d, ∃ i, Y d i := by
      intro d
      obtain ⟨x,a,b,_⟩ := loaded_original_support h (u _ d.property)
      exact bit_exists P ⟨x,a,b⟩
    have un := (bit_join_preserves Y ne).2
      (fun d _ _ => loaded_bit_agreement h (u _ d.property))
    exact ⟨fun i j a b => un i j ((pass_join s _ _).mp a) ((pass_join s _ _).mp b),
      fun i => pass_mono (fun _ => loaded_bit_allowed h)⟩
  | neg _ ih =>
    obtain ⟨a,b⟩ := ih v
    exact ⟨fun i j u w => by simpa using congrArg Bool.not (a (!i) (!j) u w),fun i => b (!i)⟩
  | merge f ih =>
    have ne := fun x => may_total (fun _ => bit_exists P) (f x)
      (original_enlarged h _ (v x))
    exact ⟨(bit_join_preserves _ ne).2 (fun x => (ih x (v x)).1),
      join_mono (fun x => (ih x (v x)).2)⟩
  | game b F f ih =>
    constructor
    · rintro i j ⟨d,r,a⟩ ⟨k,s,u⟩
      obtain rfl : d = k := funext fun x => (ih x (v x)).1 _ _ (r x) (s x)
      exact Bool.eq_iff_iff.mpr (a.symm.trans u)
    · rintro i ⟨d,r,a⟩
      exact ⟨d,fun x => (ih x (v x)).2 _ (r x),a⟩

theorem serial_disjoint (h : Invariant Vertex S Errors (Edge M) P)
    (t : Call J X Q A) (a : must M S false t) (b : must M S true t) : False := by
  obtain ⟨i,v⟩ := may_total (fun _ => bit_exists P) t (original_enlarged h _ a.1)
  have k := (unique_call h t a.1).2 i v
  exact Bool.false_ne_true ((a.2 i k).symm.trans (b.2 i k))

-- The syntax of each game component is finite, independent of its
-- carrier. The selected bit can in principle depend on the control.
structure Monitor (J K : Band) (b i : Bool) where
  State : Type
  fin : Fintype State
  test : Test K (Marked J) State
  start : State
  mode : Bool
  spec : ∀ (X : Type) (F : Field J X) (d : X → Bool),
    Win (choiceGame mode F.e (fun x => (F.g x,d x)) test) true (F.root,start) ↔
      (outcome b F d ↔ i = true)

abbrev Panel (J K : Band) := ∀ b i, Monitor J K b i

theorem panel_exists (high : 3 ≤ J.width) (width : 3 ≤ K.width) : Nonempty (Panel J K) := by
  choose Y f B q m e using fun b i => marked_observation high width b i
  exact ⟨fun b i => ⟨Y b i,f b i,B b i,q b i,m b i,e b i⟩⟩

def ask {b i : Bool} (T : Monitor J K b i) (F : Field J X) (s : X → Bool → Prop) :=
  Win (choiceGame T.mode F.e (fun x => (F.g x,s x)) (selectAt T.test)) true (F.root,T.start)

theorem ask_at {b i : Bool} (T : Monitor J K b i) (F : Field J X) (d : X → Bool) :
    ask T F (fun y => (· = d y)) ↔ (outcome b F d ↔ i = true) :=
  (select_at_exact _ _ _ _ _ _).trans (T.spec X F d)

def succeeds (C : Panel J K) (P : Text Q A → Prop) : Call J X Q A → Bool → Prop
  | .leaf w,i => Pass i w.e w.l (fun d => bit P d i) w.root
  | .merge f,i => bitJoin (fun x => succeeds C P (f x)) i
  | .neg t,i => succeeds C P t (!i)
  | .game b F f,i => ask (C b i) F (fun x => succeeds C P (f x))

theorem success_exists (C : Panel J K) (P : Text Q A → Prop)
    (t : Call J X Q A) (i : Bool) : may (bit P) t i → succeeds C P t i := by
  induction t generalizing i with
  | leaf => exact id
  | neg _ ih => exact ih _
  | merge _ ih => exact join_mono ih _
  | game b F f ih =>
    rintro ⟨d,a,u⟩
    exact select_at_mono _ _ _ _ _ (by intro x j e; subst j; exact ih x _ (a x))
      ((ask_at (C b i) F d).mpr u)

theorem success_exact (C : Panel J K) (h : Invariant Vertex S Errors (Edge M) P)
    (t : Call J X Q A) (v : All (Original M) t) (i : Bool) :
    succeeds C P t i ↔ may (bit P) t i := by
  refine ⟨?_,success_exists C P t i⟩
  induction t generalizing i with
  | leaf => exact id
  | neg _ ih => exact ih v _
  | merge _ ih => exact join_mono (fun x => ih x (v x)) _
  | game b F f ih =>
    choose d r using fun x => may_total (fun _ => bit_exists P) (f x)
      (original_enlarged h _ (v x))
    intro w
    refine ⟨d,r,(ask_at (C b i) F d).mp ?_⟩
    exact select_at_mono _ _ _ _ _ (fun x j u =>
      (unique_call h _ (v x)).1 j _ (ih x (v x) j u) (r x)) w

theorem call_cover (C : Panel J K) (h : Invariant Vertex S Errors (Edge M) P) :
    Covers (All Enlarged : Call J X Q A → Prop) (must M S)
      (fun i t => All Enlarged t ∧ succeeds C P t i) := by
  constructor
  · intro t
    refine ⟨fun a => ?_,fun ⟨_,a,_⟩ => a⟩
    obtain ⟨i,u⟩ := may_total (fun _ => bit_exists P) t a
    exact ⟨i,a,success_exists C P t i u⟩
  · intro i t a
    have e := original_enlarged h _ a.1
    obtain ⟨j,w⟩ := may_total (fun _ => bit_exists P) t e
    have k : ∀ u, succeeds C P t u → u = i := fun u v =>
      a.2 u ((unique_call h _ a.1).2 u ((success_exact C h t a.1 u).mp v))
    have s := success_exists C P t j w
    obtain rfl := k j s
    exact ⟨⟨e,s⟩,fun n => (Bool.not_eq_self _).mp (k _ n.2)⟩

end SerialProof
end Index
