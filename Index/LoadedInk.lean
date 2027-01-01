module
public import Index.InkBounds
public import Index.StartCodes
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

open Effective
theorem loaded_original_support {M : MachineRule Q A} {Start P : Text Q A → Prop}
    (h : Invariant Vertex Start Errors (Edge M) P)
    {d : Word Q A} (o : Original M d) :
    ∃ x, Vertex x ∧ SupportsLower x d ∧ ∀ y, SupportsLower y d → (P y ↔ P x) := by
  rcases o with ⟨_,⟨i,x,v,rfl⟩|⟨x,y,v,w,e,rfl⟩,rfl⟩
  · simp only [support_principal,below_tag]
    exact ⟨x,v,rfl,fun _ e => e ▸ Iff.rfl⟩
  · have l : x.length = y.length := e.elim (congrArg List.length) (edge_length M x y)
    have eq : P x ↔ P y := e.elim (fun u => u ▸ Iff.rfl) (h.2.2 x y v w)
    simp only [support_principal,below_edge _ _ _ l]
    refine ⟨x,v,Or.inl rfl,?_⟩
    rintro _ (rfl|rfl)
    · exact Iff.rfl
    · exact eq.symm

theorem loaded_bit_agreement {M : MachineRule Q A} {Start P : Text Q A → Prop}
    (h : Invariant Vertex Start Errors (Edge M) P)
    {d : Word Q A} (o : Original M d) {b c : Bool} (u : bit P d b) (v : bit P d c) : b = c := by
  obtain ⟨_,_,_,e⟩ := loaded_original_support h o
  obtain ⟨x,_,s,p⟩ := u
  obtain ⟨y,_,t,q⟩ := v
  have z := p.symm.trans ((e x s).trans ((e y t).symm.trans q))
  cases b <;> cases c <;> simp_all only [Bool.false_eq_true,iff_true,iff_false,not_true_eq_false]

theorem loaded_bit_allowed {M : MachineRule Q A} {Start P : Text Q A → Prop}
    (h : Invariant Vertex Start Errors (Edge M) P)
    {d : Word Q A} {b : Bool} (u : bit P d b) :
    (Shows Start d → b = true) ∧ (Shows Errors d → b = false) := by
  obtain ⟨x,_,s,p⟩ := u
  constructor
  · rintro ⟨i,y,l,rfl⟩
    obtain rfl := (below_tag i x y).mp ((support_principal _ _).mp s)
    exact p.mp (h.1 _ l)
  · rintro ⟨i,y,l,rfl⟩
    obtain rfl := (below_tag i x y).mp ((support_principal _ _).mp s)
    cases b
    · rfl
    · exact False.elim (h.2.1 _ l (p.mpr rfl))

theorem loaded_balance_from (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) :
    Invariant Vertex (Beginnings init bound) Errors (Edge M) balanced :=
  ⟨by rintro _ ⟨l,a,b,_,_,rfl⟩; exact (balanced_plain _ _ _ _ _ _).mpr rfl,(balanced_invariant M).2⟩

def loaded_startInk (K : Band) (init : Config Q A) (bound : ℕ) := prints K (Shows (Beginnings init bound))
def loaded_SignedInk (K : Band) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (i : Bool) (t : SheetTree K Q A) :=
  ∃ x : Term K (Readable K M), Signed (loaded_startInk K init bound) (endInk K Q A) i x ∧
    render (stamps K _) x = t

theorem loaded_readable_sub (K : Band) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (t : SheetTree K Q A)
    (h : loaded_startInk K init bound t ∨ endInk K Q A t) : Readable K M t := by
  rcases h with ⟨d,⟨i,x,p,rfl⟩,rfl⟩|⟨d,⟨i,x,p,rfl⟩,rfl⟩
  · exact ⟨_,⟨_,.inl ⟨i,x,begins_valid init bound _ p,rfl⟩,rfl⟩,rfl⟩
  · exact ⟨_,⟨_,.inl ⟨i,x,error_vertex _ p,rfl⟩,rfl⟩,rfl⟩

theorem loaded_ink_separator [Fintype Q] [Fintype A] (K : Band) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (zero : init.head = 0)
    {L : SheetTree K Q A → Prop} (test : OrderedLanguage below K L)
    (sep : Separates (loaded_SignedInk K M init bound true) (loaded_SignedInk K M init bound false) L) : Stops M init := by
  obtain ⟨Y,f,B,q,m,e⟩ := test
  let H := stamps K (Glyph Q A)
  have sp : Splits H (Readable K M) (loaded_startInk K init bound) (endInk K Q A) B q := by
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
  have yesC (d) (a : Shows (Beginnings init bound) d) : C true (showWord d) := by
    have o : Original M d := (printed _ _ _).mp (loaded_readable_sub K M init bound _ (.inl ⟨d,a,rfl⟩))
    exact (eq true _ o).mpr (s _ (fun _ v => v.1 ⟨_,a,rfl⟩))
  have noC (d) (a : Shows Errors d) : C false (showWord d) := by
    have o : Original M d := (printed _ _ _).mp (loaded_readable_sub K M init bound _ (.inr ⟨d,a,rfl⟩))
    exact (eq false _ o).mpr (t _ (fun _ v => v.2 ⟨_,a,rfl⟩))
  apply (loaded_iff M init zero bound).mpr
  let W := fun z => C true (showWord (principal z))
  have agree : ∀ x y, Legal Vertex (Edge M) x → Legal Vertex (Edge M) y →
      List.Forall₂ orderSym x y → (W x ↔ W y) := by
    intro x y a b r
    have inc : ∀ i, C i (showWord (principal x)) → C i (showWord (principal y)) :=
      fun i p => show_mono (pos i) r none p
    exact ⟨inc true,fun p => (unique _ ⟨x,a,rfl⟩).mpr
      (fun l => (unique _ ⟨y,b,rfl⟩).mp p (inc false l))⟩
  have yes : ∀ z, Tagged (Beginnings init bound) z → W z := by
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

theorem loaded_signed_sub (K : Band) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (i : Bool) (t : SheetTree K Q A)
    (h : loaded_SignedInk K M init bound i t) : UnionInk K Q A t := by
  obtain ⟨x,_,rfl⟩ := h
  exact forms_inclusion (readable_wide K M) x

-- A single value at a lower term works for every original term above it.
theorem loaded_common_value (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (x : Term K (wide K Q A)) :
    ∃ i, ∀ y : Term K (Readable K M),
      incl (render (stamps K _) x) (render (stamps K _) y) →
        Values (loaded_startInk K init bound) (endInk K Q A) y i := by
  induction x with
  | leaf x =>
    obtain ⟨_,d,h,rfl⟩ := x
    obtain ⟨i,b⟩ := bit_exists balanced h
    refine ⟨i,?_⟩
    rintro (⟨_,e,a,rfl⟩|y|⟨c,g,f⟩) r
    · have v := loaded_bit_allowed (loaded_balance_from M init bound) (bit_grows (print_compare (header_compare r).2) b)
      exact ⟨fun w => v.1 ((printed _ _ _).mp w),fun w => v.2 ((printed _ _ _).mp w)⟩
    · have := tag_inj (congrArg Prod.snd (header_compare r).1)
      contradiction
    · have := congrArg Prod.fst (header_compare r).1
      contradiction
  | neg x ih =>
    obtain ⟨i,b⟩ := ih
    refine ⟨!i,?_⟩
    rintro (y|y|⟨c,g,f⟩) r
    · have := tag_inj (congrArg Prod.snd (header_compare r).1)
      contradiction
    · rw [Values,Bool.not_not]
      exact b _ (header_compare r).2
    · have := congrArg Prod.fst (header_compare r).1
      contradiction
  | call c g f ih =>
    choose d b using ih
    refine ⟨decide (result c g d),?_⟩
    rintro (y|y|⟨a,k,s⟩) r
    · have := congrArg Prod.fst (header_compare r).1
      contradiction
    · have := congrArg Prod.fst (header_compare r).1
      contradiction
    · obtain ⟨z,t⟩ := header_compare r
      have eq : c = a := tag_inj (congrArg Prod.snd z)
      have gk : g = k := by
        funext u
        have w := t (slot u)
        rw [encode_head,encode_head] at w
        exact w
      subst k a
      refine ⟨d,fun u => b u _ ?_,decide_eq_true_iff.symm⟩
      intro w
      have m := t (w ++ true::slot u)
      simp only [← show ∀ (p : SheetTree K Q A), subtree p (true::slot u) w =
        p (w ++ true::slot u) from fun _ => rfl,encode_side] at m
      exact m

theorem loaded_rendered_no_meet (K : Band) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ)
    (u s t : SheetTree K Q A) (l : UnionInk K Q A u)
    (z : loaded_SignedInk K M init bound false s) (o : loaded_SignedInk K M init bound true t)
    (a : incl u s) (b : incl u t) : False := by
  obtain ⟨x,rfl⟩ := l
  obtain ⟨y,p,rfl⟩ := z
  obtain ⟨w,q,rfl⟩ := o
  obtain ⟨i,v⟩ := loaded_common_value M init bound x
  exact Bool.false_ne_true ((p i (v _ a)).symm.trans (q i (v _ b)))

theorem loaded_ink_disjoint (K : Band) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (t : SheetTree K Q A)
    (s : loaded_startInk K init bound t) (e : endInk K Q A t) : False := by
  obtain ⟨d,a,rfl⟩ := s
  have o : Original M d := (printed _ _ _).mp (loaded_readable_sub K M init bound _ (.inr e))
  obtain ⟨x,v,r,_⟩ := loaded_original_support (loaded_balance_from M init bound) o
  obtain ⟨i,b⟩ := bit_exists balanced (d := d) ⟨x,v,r⟩
  have k := loaded_bit_allowed (loaded_balance_from M init bound) b
  exact Bool.false_ne_true ((k.2 ((printed _ _ _).mp e)).symm.trans (k.1 a))

variable [Fintype Q] [Fintype A]

theorem loaded_ink_cover (width : 3 ≤ J.width) (high : 3 ≤ K.width) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (zero : init.head = 0)
    (h : Stops M init) :
    ∃ Y, (∀ i, OrderedLanguage below J (Y i)) ∧ Covers (UnionInk K Q A) (loaded_SignedInk K M init bound) Y := by
  obtain ⟨S,f,R,inv⟩ := (loaded_iff M init zero bound).mp h
  have ord := printed_bits J K R
  unfold OrderedLanguage at ord
  choose X fin B p m e using ord
  choose Y fy C q z using fun k : Bool × Bool => marked_low high width k.1 k.2
  let F := evalTest B p C q
  have bits : ∀ x : Term K (Readable K M), ∃ i, Values (loaded_startInk K init bound) (endInk K Q A) x i ∧
      ∀ j, Accept F (.inl j) (render (stamps K _) x) ↔ j = i := by
    apply actual_bits B p C q _ z
    rintro _ ⟨d,o,rfl⟩
    obtain ⟨x,v,r,_⟩ := loaded_original_support inv o
    obtain ⟨i,b⟩ := bit_exists (Reads R) (d := d) ⟨x,v,r⟩
    have k := loaded_bit_allowed inv b
    refine ⟨i,fun w => k.1 ((printed _ _ _).mp w),fun w => k.2 ((printed _ _ _).mp w),?_⟩
    intro j
    rw [e,printed]
    exact ⟨fun u => loaded_bit_agreement inv o u b,fun a => a.symm ▸ b⟩
  have yes : ∀ t, wide K Q A t → ∃ i, Accept (B i) (p i) t := by
    rintro _ ⟨d,l,rfl⟩
    obtain ⟨i,u⟩ := bit_exists (Reads R) l
    exact ⟨i,(e i _).mpr ⟨d,u,rfl⟩⟩
  let P := fun i t => UnionInk K Q A t ∧ Accept F (.inl i) t
  refine ⟨P,fun i => ordered_and (union_ordered width K Q A)
    ⟨_,inferInstance,F,.inl i,eval_order C q B p m,fun _ => Iff.rfl⟩,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,w⟩ := eval_coverage B p C q yes z x
      exact ⟨i,⟨x,rfl⟩,w⟩
    · exact fun ⟨_,w⟩ => w.1
  · rintro i _ ⟨x,s,rfl⟩
    obtain ⟨j,v,a⟩ := bits x
    obtain rfl := s j v
    refine ⟨⟨forms_inclusion (readable_wide K M) x,(a _).mpr rfl⟩,fun u => ?_⟩
    have imp := (a _).mp u.2
    cases j <;> contradiction

theorem loaded_ink_cover_iff (high : 3 ≤ K.width) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (zero : init.head = 0) :
    (∃ Y, (∀ i, OrderedLanguage below K (Y i)) ∧ Covers (UnionInk K Q A) (loaded_SignedInk K M init bound) Y)
      ↔ Stops M init := by
  refine ⟨?_,loaded_ink_cover high high M init bound zero⟩
  rintro ⟨Y,h,_,s⟩
  exact loaded_ink_separator K M init bound zero (h true) ⟨fun x v => (s true x v).1,fun x v => (s false x v).2⟩

end Cost
end Index
