module
public import Index.Recursive
@[expose] public section
namespace Index
variable {J : Band} {D S T : Board J → Prop}

theorem read_header {i j : Letter J} {x y : Board J}
    (h : header (tags J) i x = header (tags J) j y) : i = j ∧ x = y := by
  have e := congrArg (fun t => subtree t [false]) h
  exact ⟨congrFun h [],by simpa only [header,join_children,Bool.false_eq_true,ite_false] using e⟩

theorem tag_inj {a b : Bool} (h : sink J a = sink J b) : a = b := by
  simpa only [sink_color] using congrArg (fun c => EvenP (color J c)) h

theorem decoded_term : Function.Injective (render (tags J) (D := D)) := by
  intro x y h
  induction x generalizing y with
  | leaf x =>
    cases y with
    | leaf y => exact congrArg Term.leaf (Subtype.ext (read_header h).2)
    | neg =>
      have := tag_inj (congrArg Prod.snd (read_header h).1)
      contradiction
    | call => have := congrArg Prod.fst (read_header h).1; contradiction
  | neg x ih =>
    cases y with
    | leaf =>
      have := tag_inj (congrArg Prod.snd (read_header h).1)
      contradiction
    | neg y => exact congrArg Term.neg (ih (read_header h).2)
    | call => have := congrArg Prod.fst (read_header h).1; contradiction
  | call b g f ih =>
    cases y with
    | leaf => have := congrArg Prod.fst (read_header h).1; contradiction
    | neg => have := congrArg Prod.fst (read_header h).1; contradiction
    | call c k r =>
      obtain ⟨head,body⟩ := read_header h
      have bc : b = c := tag_inj (congrArg Prod.snd head)
      have gk : g = k := by
        funext u
        have a := congrFun body (slot u)
        rw [encode_head,encode_head] at a
        exact a
      have fr : f = r := by
        funext u
        apply ih
        have a := congrArg (fun t => subtree t (true::slot u)) body
        rw [encode_side,encode_side] at a
        exact a
      rw [bc,gk,fr]

theorem partition_leaf {L : Bool → Board J → Prop}
    (s : ∀ x, S x → L true x) (t : ∀ x, T x → L false x)
    (part : ∀ x, D x → (L true x ↔ ¬ L false x)) (x : Board J) (d : D x) :
    ∃ i, (S x → i = true) ∧ (T x → i = false) ∧ ∀ j, L j x ↔ j = i := by
  by_cases h : L true x
  · have n := (part x d).mp h
    exact ⟨true,fun _ => rfl,fun a => False.elim (n (t x a)),by intro j; cases j <;> simp [n,h]⟩
  · have y : L false x := Classical.byContradiction (fun z => h ((part x d).mpr z))
    exact ⟨false,fun a => False.elim (h (s x a)),fun _ => rfl,by intro j; cases j <;> simp [y,h]⟩

theorem partition_evaluator (width : 3 ≤ J.width) (part : Partition J D S T) :
    ∃ L : Bool → Board J → Prop, (∀ i, Recognizes J (L i)) ∧
      ∀ x : Term J D, ∃ i, Values S T x i ∧ ∀ j, L j (render (tags J) x) ↔ j = i := by
  obtain ⟨U,r,s,t,d⟩ := part
  unfold Recognizes at r
  choose X fin B p e using r
  choose Y fy C q z using fun k : Bool × Bool => marked_tests width k.1 k.2
  let F := evalTest B p C q
  refine ⟨fun j => Accept F (.inl j),fun j => ⟨_,inferInstance,F,_,fun _ => Iff.rfl⟩,
    actual_bits B p C q ?_ z⟩
  intro x v
  obtain ⟨i,a,b,h⟩ := partition_leaf s t d x v
  exact ⟨i,a,b,fun j => (e j x).trans (h j)⟩

variable {Q G : Type} [Fintype Q] [Fintype G]

theorem forced_disjoint (J : Band) (M : MachineRule Q G) (t : Board J) :
    forcedTerms M (tags J) false t → ¬ forcedTerms M (tags J) true t := by
  rintro ⟨x,h,rfl⟩ ⟨y,k,e⟩
  obtain rfl := decoded_term e
  obtain ⟨i,w⟩ := values_exist (valid_promise J M).2.1 y
  exact Bool.false_ne_true ((h i w).symm.trans (k i w))

theorem separation_iff (width : 3 ≤ J.width) (M : MachineRule Q G) :
    (∃ L, Recognizes J L ∧ Separates (forcedTerms M (tags J) true)
      (forcedTerms M (tags J) false) L) ↔ Halts M := by
  constructor
  · rintro ⟨_,h,e⟩
    exact separator_implies_halts M (tags J) h e
  · intro h
    obtain ⟨L,r,e⟩ := partition_evaluator width ((partition_iff J M).mpr h)
    refine ⟨L true,r true,?_,?_⟩
    · rintro _ ⟨x,s,rfl⟩
      obtain ⟨i,v,a⟩ := e x
      exact (a true).mpr (s i v).symm
    · rintro _ ⟨x,s,rfl⟩ p
      obtain ⟨i,v,a⟩ := e x
      exact Bool.false_ne_true ((s i v).symm.trans ((a true).mp p).symm)

end Index
