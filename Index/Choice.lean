module
public import Index.Description
public import Index.Prescribed
@[expose] public section
namespace Index

-- A program can inspect the entire rule table. The bound is required
-- only where the input machine halts.
theorem no_deadline (b : ℕ × ℕ → ℕ) (hb : Computable b) :
    ∃ (n : ℕ) (Q G : Type) (_ : Fintype Q) (_ : Fintype G)
      (M : MachineRule Q G) (u : Naming Q) (v : Naming G),
      Fintype.card Q ≤ n ∧ Fintype.card G ≤ n ∧ Halts M ∧
      computation M (b (description n M u v)) ≠ none := by
  obtain ⟨n,Q,G,f,g,M,q,s,halt,live⟩ :=
    unbounded_running_time _ (running_computable hb limit_computable)
  let u := Fintype.equivFin Q
  let v := Fintype.equivFin G
  refine ⟨n,Q,G,f,g,M,u,v,q,s,halt,fun dead => live (dead_stays dead ?_)⟩
  exact running_bound b n _ _ (description_bound M u v q s)

theorem sections_prescribed {J K : Band} {Q G R : Type} [Fintype Q] [Fintype G] [Fintype R]
    (M : MachineRule Q G) (B : Test K (Letter J) R) (q : R) (a : Letter J)
    (test : Recognizes J (Accept B q))
    (diag : ∀ x, prescribed J M x → Accept B q (joinAt a x x))
    (miss : ∀ x y, forcedTerms M (tags J) false x → forcedTerms M (tags J) true y →
      ¬ Accept B q (joinAt a x y)) :
    let V := forcedTerms M (tags J)
    let L := fun x => ∃ y, V true y ∧ Accept B q (joinAt a x y)
    Recognizes J L ∧ Separates (V true) (V false) L ∧
      ∃ D : Test K (Letter J) (Option R), (∀ x, Accept D none x ↔ L x) ∧
        Fintype.card (Option R) = Fintype.card R + 1 := by
  obtain ⟨Y,f,C,c,e⟩ := test
  obtain ⟨D,d⟩ := section_bound B q a (forcedTerms M (tags J) true)
  obtain ⟨E,k⟩ := section_bound C c a (forcedTerms M (tags J) true)
  refine ⟨⟨_,inferInstance,E,none,fun x => ?_⟩,⟨?_,?_⟩,D,d,Fintype.card_option⟩
  · simp only [k,e]
  · exact fun x p => ⟨x,p,diag x (forced_sub J M true x p)⟩
  · exact fun x n ⟨y,p,r⟩ => miss x y n p r

-- Even the number of states cannot have a total computable upper
-- bound. The automaton, priority interval and root may all vary.
theorem no_section_choice (J : Band) (b : ℕ × ℕ → ℕ) (hb : Computable b) :
    ¬ (∀ (n : ℕ) (Q G : Type) [Fintype Q] [Fintype G] (M : MachineRule Q G)
        (u : Naming Q) (v : Naming G), Fintype.card Q ≤ n → Fintype.card G ≤ n → Halts M →
       ∃ (K : Band) (R : Type) (_ : Fintype R) (B : Test K (Letter J) R) (r : R) (a : Letter J),
        Fintype.card R ≤ b (description n M u v) ∧ Recognizes J (Accept B r) ∧
        (∀ x, prescribed J M x → Accept B r (joinAt a x x)) ∧
        ∀ x y, forcedTerms M (tags J) false x → forcedTerms M (tags J) true y →
          ¬ Accept B r (joinAt a x y)) := by
  intro chooseB
  have c : Computable (fun i => 2^(2^(b i+1)) : ℕ × ℕ → ℕ) :=
    pow_computable.comp (pow_computable.comp (Primrec.nat_add.to_comp.comp hb (.const 1)))
  obtain ⟨n,Q,G,f,g,M,u,v,q,s,halt,live⟩ := no_deadline _ c
  obtain ⟨K,R,fin,B,r,a,size,test,diag,miss⟩ := chooseB n Q G M u v q s halt
  apply live
  have dead := independent_deadline M (tags J) B r a test
    (fun x p => diag x (forced_sub J M true x p)) miss
  exact dead_stays dead (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ size)))

end Index
