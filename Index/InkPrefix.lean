module
public import Index.LoadedInk
@[expose] public section
namespace Index
namespace Cost
open Compile Effective
open scoped Classical


variable {G : Type}

def rowPrefix (J : Band) (w : List (Sym G)) (T : List (Sym G) → Prop) (t : Page J G) :=
  ∃ z, T z ∧ printWord J (principal (w ++ z)) = t

def growRow (J : Band) (z : Sym G) (L : Page J G → Prop) (t : Page J G) :=
  (t [] = .inr (fun b => orderSym b z) ∧ subtree t [true] = white J G) ∧ L (subtree t [false])

theorem grow_eq (J : Band) (z : Sym G) (w : List (Sym G)) (T : List (Sym G) → Prop) :
    rowPrefix J (z :: w) T = growRow J z (rowPrefix J w T) := by
  funext t
  apply propext
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨⟨rfl,join_parts.2.2⟩,v,h,join_parts.2.1.symm⟩
  · rintro ⟨⟨a,r⟩,v,h,u⟩
    have eq := join_rebuild t
    rw [a,r,← u] at eq
    exact ⟨v,h,eq⟩

theorem grow_code (J : Band) (al : Listing (Ink J G)) (z : Sym G) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n,
      fixedLang al (larger J) (f n) = growRow J z (fixedLang al (larger J) n) := by
  let a : Ink J G := .inl (pad J)
  have w : Recognizes (larger J) (fun t => t = white J G) :=
    ⟨_,inferInstance,everywhere _ (· = a),(),fun t => (all_exact _ _ t).trans
      ⟨fun f => funext f,by rintro rfl; exact fun _ => rfl⟩⟩
  obtain ⟨y⟩ := fixed_available w
  obtain ⟨r⟩ := fixed_available (root_letter (larger J)
    (fun b : Ink J G => b = .inr (fun c => orderSym c z)))
  let x := fixedAnd r (fixedNext y true)
  have h := constant_table (X := ℕ) al a (forgetBand x)
  have k := next_fixed (fixedCode al a (larger J)) (fixed_observed al a (larger J) .id) false
  exact fixed_synthesis _ (and_fixed (fun _ => x) _ h k)

theorem ink_union_code (J : Band) (al : Listing (Ink J G)) :
    ∃ f : Duo → ℕ, Computable f ∧
      ∀ p, fixedLang al (larger J) (f p) = fun t => fixedLang al (larger J) p.1 t ∨ fixedLang al (larger J) p.2 t := by
  have h := fixed_observed al (.inl (pad J)) (larger J) (f := fun z : Duo => z.1) .fst
  have k := fixed_observed al (.inl (pad J)) (larger J) (f := fun z : Duo => z.2) .snd
  exact fixed_synthesis _ (or_fixed _ _ h k)

variable [Listable G]

theorem ink_empty_code (J : Band) (al : Listing (Ink J G)) (T : List (Sym G) → Prop)
    (p : Plan (fun P => ∃ x, T x ∧ P x)) :
    ∃ k, fixedLang al (larger J) k = rowPrefix J [] T := by
  let D := readerFor p
  let _ := enumerated D.listing
  have test : Recognizes (larger J) (rowPrefix J [] T) := by
    apply iff_language (print_exact (larger J) J D.reader)
    intro t
    change (∃ d, (∃ z, Hits D z ∧ d = principal z) ∧ printWord J d = t) ↔ _
    simp only [D,reader_for,rowPrefix,List.nil_append]
    exact ⟨fun ⟨_,⟨z,h,rfl⟩,e⟩ => ⟨z,h,e⟩,fun ⟨z,h,e⟩ => ⟨_,⟨z,h,rfl⟩,e⟩⟩
  obtain ⟨x⟩ := fixed_available test
  exact ⟨_,fixed_number al x⟩

theorem ink_repeat_code (J : Band) (al : Listing (Ink J G)) (z : Sym G) (T : List (Sym G) → Prop)
    (p : Plan (fun P => ∃ x, T x ∧ P x)) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ n, fixedLang al (larger J) (f n) = rowPrefix J (List.replicate n z) T := by
  obtain ⟨g,c,e⟩ := grow_code J al z
  obtain ⟨init,base⟩ := ink_empty_code J al T p
  let f : ℕ → ℕ := Nat.rec init (fun _ i => g i)
  have step : Computable₂ (fun (_ : ℕ) (u : ℕ × ℕ) => g u.2) :=
    (c.comp (Computable.snd.comp .snd)).to₂
  refine ⟨f,Computable.nat_rec .id (.const init) step,fun n => ?_⟩
  induction n with
  | zero => exact base
  | succ n ih =>
    change fixedLang al (larger J) (g (f n)) = _
    rw [e,ih,List.replicate_succ,grow_eq]

theorem ink_prefix_code (J : Band) (al : Listing (Ink J G)) (w : List (Sym G)) (z : Sym G) (T : List (Sym G) → Prop)
    (p : Plan (fun P => ∃ x, T x ∧ P x)) :
    ∃ f : ℕ → ℕ, Computable f ∧
      ∀ n, fixedLang al (larger J) (f n) = rowPrefix J (w ++ List.replicate n z) T := by
  induction w with
  | nil => exact ink_repeat_code J al z T p
  | cons a w ih =>
    obtain ⟨f,h,k⟩ := ih
    obtain ⟨g,c,e⟩ := grow_code J al a
    exact ⟨_,c.comp h,fun n => by simp only [e,k,List.cons_append,grow_eq]⟩

variable {Q G : Type} [Listable Q] [Listable G] [Inhabited G]

def inkRow (J : Band) (M : MachineRule Q (Sheet G)) (a b c : G) (i : Bool) (n : ℕ) :=
  rowPrefix J (tagWord i (opening M a b) ++ List.replicate n (.inl (i,cell Q c)))
    (TaggedTail (cell Q (default : G)) i)

omit [Listable Q] [Listable G] in
theorem ink_rows (J : Band) (M : MachineRule Q (Sheet G)) (a b c : G) (n : ℕ) :
    loaded_startInk J (loaded M (a :: b :: List.replicate n c)) (n+2) =
      fun t => inkRow J M a b c false n t ∨ inkRow J M a b c true n t := by
  funext t
  apply propext
  suffices loaded_startInk J (loaded M (a :: b :: List.replicate n c)) (n+2) t ↔
      ∃ i, inkRow J M a b c i n t from
    this.trans ⟨fun ⟨i,h⟩ => by cases i; exact .inl h; exact .inr h,
      fun h => h.elim (fun v => ⟨false,v⟩) (fun v => ⟨true,v⟩)⟩
  constructor
  · rintro ⟨_,⟨i,x,h,rfl⟩,p⟩
    obtain ⟨y,u,rfl⟩ := (initial_iff _ _ _ _ _ _).mp h
    exact ⟨i,_,⟨y,u,rfl⟩,by simpa only [tagWord,List.map_append,List.map_replicate] using p⟩
  · rintro ⟨i,_,⟨y,u,rfl⟩,p⟩
    exact ⟨_,⟨i,_,(initial_iff _ _ _ _ _ _).mpr ⟨y,u,rfl⟩,rfl⟩,
      by simpa only [tagWord,List.map_append,List.map_replicate] using p⟩

theorem ink_seed_code (J : Band) (al : Listing (Ink J (Glyph Q (Sheet G)))) (M : MachineRule Q (Sheet G)) (a b c : G) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n,
      fixedLang al (larger J) (f n) = loaded_startInk J (loaded M (a :: b :: List.replicate n c)) (n+2) := by
  have h : ∀ i, ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, fixedLang al (larger J) (f n) = inkRow J M a b c i n :=
    fun i => ink_prefix_code J al _ _ _ (tail_tags _ i)
  obtain ⟨f,u,r⟩ := h false
  obtain ⟨g,v,s⟩ := h true
  obtain ⟨w,d,e⟩ := ink_union_code J al
  refine ⟨_,d.comp (u.pair v),fun n => ?_⟩
  simp only [e,r,s,ink_rows]

end Cost
end Index
