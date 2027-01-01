module
public import Index.MuEnumeration
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 1200000
variable {J : Band} {A V : Type}

variable (al : Listing A) (R : A → A → Prop)

-- All closed formulas in a fixed band share the same de Bruijn convention.
noncomputable def number (p : Mu J Unit A Empty) := (write al R Empty.elim p).1

theorem unique (p q : Mu J Unit A Empty) (h : number al R p = number al R q) : p = q :=
  write_inj al R p _ (by intro v; cases v) q h

noncomputable def candidates (J : Band) (positiveOnly : Bool) (n : ℕ) : List ℕ :=
  ((stage al R J n).filter fun z =>
    decide (z.2.1 = []) && z.2.2.1 && (!positiveOnly || z.2.2.2)).map Prod.fst

theorem candidates_rec (J : Band) (positiveOnly : Bool) :
    Primrec (candidates al R J positiveOnly) := by
  apply mapP _ (fstP .snd)
  exact filterP (stage_rec al R J) (by program)

theorem empty_environment (s : Entry) :
    covers (Empty.elim : Empty → ℕ) s ↔ s.2.1 = [] := by
  simp [covers,List.eq_nil_iff_forall_not_mem]

theorem correct (p : Mu J Unit A Empty) (b : Bool) (n : ℕ) :
    number al R p ∈ candidates al R J b n ↔
    write al R Empty.elim p ∈ stage al R J n ∧ p.ranked Empty.elim ∧
      (b = true → p.positive R) := by
  have t (q : Mu J Unit A Empty) :
      (write al R Empty.elim q).2.2.1 = true ↔ q.ranked Empty.elim := by
    rw [ranked al R q Empty.elim (by intro v; cases v)]
    simp [fits]
  simp only [candidates,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,
    ← empty_environment,Bool.or_eq_true,Bool.not_eq_true']
  constructor
  · rintro ⟨s,⟨k,⟨d,y⟩,u⟩,w⟩
    obtain ⟨q,rfl⟩ := reflection al R _ _ k _ d
    obtain rfl := unique al R q p w
    exact ⟨k,(t _).mp y,fun e => (positive _ _ _ _).mp
      (u.resolve_left (by rw [e]; decide))⟩
  · rintro ⟨k,y,w⟩
    refine ⟨_,⟨k,⟨covers_write _ _ _ _,(t _).mpr y⟩,?_⟩,rfl⟩
    cases b
    · exact .inl rfl
    · exact .inr ((positive _ _ _ _).mpr (w rfl))

theorem exact_list (J : Band) (b : Bool) (n k : ℕ) :
    k ∈ candidates al R J b n ↔
      ∃ p : Mu J Unit A Empty, number al R p = k ∧
        write al R Empty.elim p ∈ stage al R J n ∧ p.ranked Empty.elim ∧
        (b = true → p.positive R) := by
  constructor
  · intro h
    obtain ⟨s,w,rfl⟩ := List.mem_map.mp h
    obtain ⟨l,z⟩ := List.mem_filter.mp w
    have a := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp z).1).1
    obtain ⟨p,rfl⟩ := reflection al R _ _ l Empty.elim ((empty_environment s).mpr (of_decide_eq_true a))
    exact ⟨p,rfl,(correct _ _ _ _ _).mp h⟩
  · rintro ⟨p,rfl,h⟩
    exact (correct _ _ _ _ _).mpr h

theorem syntax_re (J : Band) (b : Bool) :
    REPred (fun k => ∃ p : Mu J Unit A Empty,
      number al R p = k ∧ p.ranked Empty.elim ∧ (b = true → p.positive R)) := by
  apply search_re (f := fun k n => (candidates al R J b n).contains k)
    (hasP ((candidates_rec al R J b).comp .snd) .fst).to₂
  intro k
  simp only [List.contains_iff_mem,exact_list]
  constructor
  · rintro ⟨_,p,e,_,h⟩
    exact ⟨p,e,h⟩
  · rintro ⟨p,e,h⟩
    obtain ⟨n,w⟩ := occurrence al R p Empty.elim
    exact ⟨n,p,e,w,h⟩

end SyntaxCode
end Index
