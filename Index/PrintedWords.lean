module
public import Index.DisplayCover
public import Index.CostBounds
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

abbrev Ink (K : Band) (X : Type) := Letter K ⊕ (Sym X → Prop)
abbrev Page (K : Band) (X : Type) := Tree (Ink K X)
def below : Ink K X → Ink K X → Prop
  | .inl a, .inl b => a = b
  | .inr S, .inr T => ∀ r, S r → T r
  | _, _ => False

def stamps (K : Band) (X : Type) : Headers K (Ink K X) :=
  ⟨.inl (tags K).leaf,.inl (tags K).neg,fun b => .inl ((tags K).game b),Sum.inl,.inl (pad K)⟩

def white (K : Band) (X : Type) : Page K X := fun _ => .inl (pad K)
def printWord (K : Band) : Display X → Page K X
  | [] => white K X
  | S::d => joinAt (.inr S) (printWord K d) (white K X)

def inkLetter (K : Band) (x : Panel X) : Ink K X :=
  if x.1 then .inr x.2 else .inl (pad K)

theorem print_show (K : Band) (d : Display X) :
    inkLetter K ∘ showWord d = printWord K d := by
  induction d with
  | nil => rfl
  | cons S d ih =>
    rw [showWord,printWord,← ih]
    funext u
    simp only [Function.comp_apply,joinAt]
    split
    · rfl
    · split <;> rfl

theorem print_compare {d e : Display X}
    (h : ∀ u, below (printWord K d u) (printWord K e u)) : Grows d e := by
  induction d generalizing e with
  | nil =>
    cases e with
    | nil => exact .nil
    | cons => exact (show False from h []).elim
  | cons S d ih =>
    cases e with
    | nil => exact (show False from h []).elim
    | cons T e =>
      refine .cons (h []) (ih ?_)
      intro u
      have l : ∀ i, below (subtree (printWord K (S::d)) [false] i)
          (subtree (printWord K (T::e)) [false] i) := fun i => h _
      simpa only [printWord,join_children,Bool.false_eq_true,ite_false] using l u

theorem print_inj (K : Band) : Function.Injective (printWord (X := X) K) := by
  intro d e h
  induction d generalizing e with
  | nil =>
    cases e with
    | nil => rfl
    | cons => exact False.elim (by have q := congrFun h []; cases q)
  | cons S d ih =>
    cases e with
    | nil => exact False.elim (by have q := congrFun h []; cases q)
    | cons T e =>
      have a : (Sum.inr S : Ink K X) = .inr T := congrFun h []
      have b := congrArg (fun t => subtree t [false]) h
      simp only [printWord,join_children,Bool.false_eq_true,ite_false] at b
      rw [Sum.inr.inj a,ih b]

def prints (K : Band) (P : Display X → Prop) (t : Page K X) :=
  ∃ d, P d ∧ printWord K d = t

theorem printed (K : Band) (P : Display X → Prop) (d : Display X) :
    prints K P (printWord K d) ↔ P d :=
  ⟨fun ⟨_,p,h⟩ => print_inj K h ▸ p,fun p => ⟨_,p,rfl⟩⟩

def Readable (K : Band) (M : MachineRule Q A) := prints K (Original M)
def wide (K : Band) (Q A : Type) := prints K (Enlarged (Q := Q) (A := A))
def startInk (K : Band) (M : MachineRule Q A) := prints K (Shows (Starts M))
def endInk (K : Band) (Q A : Type) := prints K (Shows (Errors (Q := Q) (G := A)))
abbrev SheetTree (K : Band) (Q A : Type) := Page K (Glyph Q A)
def UnionInk (K : Band) (Q A : Type) (t : SheetTree K Q A) :=
  ∃ x : Term K (wide K Q A), render (stamps K _) x = t
def SignedInk (K : Band) (M : MachineRule Q A) (i : Bool) (t : SheetTree K Q A) :=
  ∃ x : Term K (Readable K M), Signed (startInk K M) (endInk K Q A) i x ∧
    render (stamps K _) x = t

theorem readable_sub (K : Band) (M : MachineRule Q A) (t : SheetTree K Q A)
    (h : startInk K M t ∨ endInk K Q A t) : Readable K M t := by
  rcases h with ⟨d,⟨i,x,p,rfl⟩,rfl⟩|⟨d,⟨i,x,p,rfl⟩,rfl⟩
  · exact ⟨_,⟨_,.inl ⟨i,x,start_vertex M _ p,rfl⟩,rfl⟩,rfl⟩
  · exact ⟨_,⟨_,.inl ⟨i,x,error_vertex _ p,rfl⟩,rfl⟩,rfl⟩

theorem ink_separator [Fintype Q] [Fintype A] (K : Band) (M : MachineRule Q A)
    {L : SheetTree K Q A → Prop} (test : OrderedLanguage below K L)
    (sep : Separates (SignedInk K M true) (SignedInk K M false) L) : Halts M := by
  obtain ⟨Y,f,B,q,m,e⟩ := test
  let H := stamps K (Glyph Q A)
  have sp : Splits H (Readable K M) (startInk K M) (endInk K Q A) B q := by
    intro x b s
    rw [e]
    cases b
    · exact iff_of_false (sep.2 _ ⟨x,s,rfl⟩) Bool.false_ne_true
    · exact iff_of_true (sep.1 _ ⟨x,s,rfl⟩) rfl
  obtain ⟨P,h,k,s,t⟩ := components (termSystem H B q sp)
  let Z := fun i : Bool => if i then P else fun x => ¬ P x
  let D := fun i => rootTest B (lifted H B (Z i) H.leaf)
  let C := fun i => Accept (pull (D i) (inkLetter K)) none
  have good : ∀ i, Upper (termLE H B) (Z i) := by
    intro i; cases i
    · exact k
    · exact h
  have eq : ∀ i d (a : Original M d), C i (showWord d) ↔
      Z i (.leaf ⟨printWord K d,⟨d,a,rfl⟩⟩) := by
    intro i d a
    change Accept (D i) none (inkLetter K ∘ showWord d) ↔ _
    unfold D
    rw [print_show,root_exact]
    exact lifted_exact (good i) (x := .leaf ⟨_,⟨d,a,rfl⟩⟩) rfl
  have pos (i : Bool) : OrderedTest bitInclusion (pull (D i) (inkLetter K)) := by
    rintro r ⟨a,U⟩ ⟨b,V⟩ ⟨l,j⟩ W
    change a = b at l
    subst b
    have inc : below (inkLetter K (a,U)) (inkLetter K (a,V)) := by
      cases a
      · exact rfl
      · exact j
    cases r with
    | none => exact (lifted H B (Z i) H.leaf).mono _ _ (fun y => m y _ _ inc _)
    | some r => exact m r _ _ inc _
  have unique (d) (a : Original M d) : C true (showWord d) ↔ ¬ C false (showWord d) := by
    rw [eq true d a,eq false d a]
    exact not_not.symm
  have yesC (d) (a : Shows (Starts M) d) : C true (showWord d) := by
    have o : Original M d := (printed _ _ _).mp (readable_sub K M _ (.inl ⟨d,a,rfl⟩))
    exact (eq true _ o).mpr (s _ (fun _ v => v.1 ⟨_,a,rfl⟩))
  have noC (d) (a : Shows Errors d) : C false (showWord d) := by
    have o : Original M d := (printed _ _ _).mp (readable_sub K M _ (.inr ⟨d,a,rfl⟩))
    exact (eq false _ o).mpr (t _ (fun _ v => v.2 ⟨_,a,rfl⟩))
  apply (invariant_iff M).mpr
  let W := fun z => C true (showWord (principal z))
  have agree : ∀ x y, Legal Vertex (Edge M) x → Legal Vertex (Edge M) y →
      List.Forall₂ orderSym x y → (W x ↔ W y) := by
    intro x y a b r
    have inc : ∀ i, C i (showWord (principal x)) → C i (showWord (principal y)) :=
      fun i p => show_mono (pos i) r none p
    exact ⟨inc true,fun p => (unique _ ⟨x,a,rfl⟩).mpr
      (fun l => (unique _ ⟨y,b,rfl⟩).mp p (inc false l))⟩
  have yes : ∀ z, Tagged (Starts M) z → W z := by
    rintro _ ⟨i,x,v,rfl⟩
    exact yesC _ ⟨i,x,v,rfl⟩
  have no : ∀ z, Tagged Errors z → ¬ W z := by
    rintro _ ⟨i,x,v,rfl⟩ p
    exact (unique _ ⟨_,.inl ⟨i,x,error_vertex x v,rfl⟩,rfl⟩).mp p (noC _ ⟨i,x,v,rfl⟩)
  have inv := edges_identify (edge_length M) W agree yes no
  let R := unscan (pull (D true) (inkLetter K)) none
  have eq : Reads R = fun x => W (tagWord false x) :=
    funext fun x => propext (unscan_exact _ _ _)
  exact ⟨_,inferInstance,R,eq.symm ▸ inv⟩

end Cost
end Index
