module
public import Index.InkReader
public import Index.InkEval
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

def incl (t s : Page K X) := ∀ u, below (t u) (s u)

theorem ink_refl (a : Ink K X) : below a a := by
  cases a
  · exact rfl
  · exact fun _ => id

theorem ink_trans (a b c : Ink K X) (h : below a b) (k : below b c) : below a c := by
  cases a <;> cases b <;> cases c <;> simp only [below] at *
  all_goals first | exact h.trans k | exact fun i z => k i (h i z)

theorem header_compare {a b : Letter K} {u v : Page K X}
    (h : incl (header (stamps K X) (.inl a) u) (header (stamps K X) (.inl b) v)) :
    a = b ∧ incl u v := by
  refine ⟨h [],fun w => ?_⟩
  have k : ∀ z, below (subtree (header (stamps K X) (.inl a) u) [false] z)
      (subtree (header (stamps K X) (.inl b) v) [false] z) := fun z => h _
  simpa only [header,join_children,Bool.false_eq_true,ite_false] using k w

theorem readable_wide (K : Band) (M : MachineRule Q A) :
    ∀ t, Readable K M t → wide K Q A t := by
  rintro _ ⟨d,h,rfl⟩
  obtain ⟨x,v,s,_⟩ := original_support (balanced_invariant M) h
  exact ⟨d,⟨x,v,s⟩,rfl⟩

theorem signed_sub (K : Band) (M : MachineRule Q A) (i : Bool) (t : SheetTree K Q A)
    (h : SignedInk K M i t) : UnionInk K Q A t := by
  obtain ⟨x,_,rfl⟩ := h
  exact forms_inclusion (readable_wide K M) x

-- A single value at a lower term works for every original term above it.
theorem common_value (M : MachineRule Q A) (x : Term K (wide K Q A)) :
    ∃ i, ∀ y : Term K (Readable K M),
      incl (render (stamps K _) x) (render (stamps K _) y) →
        Values (startInk K M) (endInk K Q A) y i := by
  induction x with
  | leaf x =>
    obtain ⟨_,d,h,rfl⟩ := x
    obtain ⟨i,b⟩ := bit_exists balanced h
    refine ⟨i,?_⟩
    rintro (⟨_,e,a,rfl⟩|y|⟨c,g,f⟩) r
    · have v := bit_allowed (balanced_invariant M) (bit_grows (print_compare (header_compare r).2) b)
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

theorem rendered_no_meet (K : Band) (M : MachineRule Q A)
    (u s t : SheetTree K Q A) (l : UnionInk K Q A u)
    (z : SignedInk K M false s) (o : SignedInk K M true t)
    (a : incl u s) (b : incl u t) : False := by
  obtain ⟨x,rfl⟩ := l
  obtain ⟨y,p,rfl⟩ := z
  obtain ⟨w,q,rfl⟩ := o
  obtain ⟨i,v⟩ := common_value M x
  exact Bool.false_ne_true ((p i (v _ a)).symm.trans (q i (v _ b)))

theorem ink_disjoint (K : Band) (M : MachineRule Q A) (t : SheetTree K Q A)
    (s : startInk K M t) (e : endInk K Q A t) : False := by
  obtain ⟨d,a,rfl⟩ := s
  have o : Original M d := (printed _ _ _).mp (readable_sub K M _ (.inr e))
  obtain ⟨x,v,r,_⟩ := original_support (balanced_invariant M) o
  obtain ⟨i,b⟩ := bit_exists balanced (d := d) ⟨x,v,r⟩
  have k := bit_allowed (balanced_invariant M) b
  exact Bool.false_ne_true ((k.2 ((printed _ _ _).mp e)).symm.trans (k.1 a))

variable [Fintype Q] [Fintype A]

theorem union_ordered (width : 3 ≤ J.width) (K : Band) (Q A : Type) [Fintype Q] [Fintype A] :
    OrderedLanguage below J (UnionInk K Q A) := by
  have v : WordRegular (Vertex (Q := Q) (G := A)) :=
    language_of (build_vertex Q A) (by simp)
  obtain ⟨S,f,B,e⟩ := v
  refine ordered_layouts width (ordered_iff (print_order J K B) ?_)
  intro t
  exact exists_congr fun _ => and_congr (exists_congr fun _ => by rw [e,and_comm]) Iff.rfl

theorem printed_bits [Fintype Y] (J K : Band) (B : Reader (Glyph Q A) Y) (i : Bool) :
    OrderedLanguage below J (prints K (fun d => bit (Reads B) d i)) := by
  have v : WordRegular (Vertex (Q := Q) (G := A)) :=
    language_of (build_vertex Q A) (by simp)
  obtain ⟨S,f,T,e⟩ := v
  let R : Reader (Glyph Q A) (S × Y) := ⟨(T.start,B.start),
    fun z a => (T.next z.1 a,B.next z.2 a),fun z => T.final z.1 ∧ (B.final z.2 ↔ i = true)⟩
  have both : ∀ (x : Text Q A) z, x.foldl R.next z =
      (x.foldl T.next z.1,x.foldl B.next z.2) := by
    intro x
    induction x with
    | nil => exact fun _ => rfl
    | cons a x ih => exact fun z => ih _
  have eq : ∀ x, Reads R x ↔ Vertex x ∧ (Reads B x ↔ i = true) := by
    intro x
    rw [← e]
    unfold Reads
    rw [both]
  apply ordered_iff (print_order J K R)
  intro t
  exact exists_congr fun _ => and_congr (exists_congr fun _ => by rw [eq,and_left_comm]) Iff.rfl

theorem ink_cover (width : 3 ≤ J.width) (high : 3 ≤ K.width) (M : MachineRule Q A)
    (h : Halts M) :
    ∃ Y, (∀ i, OrderedLanguage below J (Y i)) ∧ Covers (UnionInk K Q A) (SignedInk K M) Y := by
  obtain ⟨S,f,R,inv⟩ := (invariant_iff M).mp h
  have ord := printed_bits J K R
  unfold OrderedLanguage at ord
  choose X fin B p m e using ord
  choose Y fy C q z using fun k : Bool × Bool => marked_low high width k.1 k.2
  let F := evalTest B p C q
  have bits : ∀ x : Term K (Readable K M), ∃ i, Values (startInk K M) (endInk K Q A) x i ∧
      ∀ j, Accept F (.inl j) (render (stamps K _) x) ↔ j = i := by
    apply actual_bits B p C q _ z
    rintro _ ⟨d,o,rfl⟩
    obtain ⟨x,v,r,_⟩ := original_support inv o
    obtain ⟨i,b⟩ := bit_exists (Reads R) (d := d) ⟨x,v,r⟩
    have k := bit_allowed inv b
    refine ⟨i,fun w => k.1 ((printed _ _ _).mp w),fun w => k.2 ((printed _ _ _).mp w),?_⟩
    intro j
    rw [e,printed]
    exact ⟨fun u => bit_agreement inv o u b,fun a => a.symm ▸ b⟩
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

theorem ink_cover_iff (high : 3 ≤ K.width) (M : MachineRule Q A) :
    (∃ Y, (∀ i, OrderedLanguage below K (Y i)) ∧ Covers (UnionInk K Q A) (SignedInk K M) Y)
      ↔ Halts M := by
  refine ⟨?_,ink_cover high high M⟩
  rintro ⟨Y,h,_,s⟩
  exact ink_separator K M (h true) ⟨fun x v => (s true x v).1,fun x v => (s false x v).2⟩

end Cost
end Index
