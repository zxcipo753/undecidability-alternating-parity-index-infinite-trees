module
public import Index.SignedPrograms
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {J : Band}

abbrev boards (J : Band) := listing (Letter J)

def TriplePromise (J : Band) (p : Trio) :=
  (∀ t, boardLang J p.2.1 t ∨ boardLang J p.2.2 t → boardLang J p.1 t) ∧
    (∀ t, boardLang J p.2.1 t → ¬ boardLang J p.2.2 t)

def TripleYes (J : Band) (p : Trio) :=
  TriplePromise J p ∧ Partition J (boardLang J p.1) (boardLang J p.2.1) (boardLang J p.2.2)

def PairPromise (J : Band) (p : Duo) :=
  ∀ t, meaningOf (boards J) p.1 t → ¬ meaningOf (boards J) p.2 t

theorem signed_one (J : Band) (b : Bool) :
    ∃ f : Trio → ℕ, Computable f ∧ ∀ p, TriplePromise J p →
      (∃ u, readNumber (boards J) (f p) = some u) ∧
      meaningOf (boards J) (f p) =
        Sign (boardLang J p.1) (boardLang J p.2.1) (boardLang J p.2.2) b := by
  obtain ⟨f,c,h⟩ := compile_family (signed_observed J b)
  refine ⟨f,c,fun p w => ⟨(h p).1,?_⟩⟩
  refine (h p).2.trans (funext fun t => propext ?_)
  exact ((signedInstance J b p).spec t).symm.trans
    (signs_exact (boardCode J p.1) (boardCode J p.2.1) (boardCode J p.2.2) w.2 b t)

theorem signed_pair (J : Band) :
    ∃ f : Trio → Duo, Computable f ∧ ∀ p, TriplePromise J p →
      let F := Sign (boardLang J p.1) (boardLang J p.2.1) (boardLang J p.2.2)
      (∃ u v, readNumber (boards J) (f p).1 = some u ∧ readNumber (boards J) (f p).2 = some v) ∧
      meaningOf (boards J) (f p).1 = F true ∧ meaningOf (boards J) (f p).2 = F false ∧
      PairPromise J (f p) := by
  obtain ⟨s,a,x⟩ := signed_one J true
  obtain ⟨t,b,y⟩ := signed_one J false
  refine ⟨_,a.pair b,fun p h => ?_⟩
  obtain ⟨⟨u,e⟩,r⟩ := x p h
  obtain ⟨⟨v,g⟩,w⟩ := y p h
  refine ⟨⟨u,v,e,g⟩,r,w,?_⟩
  change ∀ z, meaningOf (boards J) (s p) z → ¬ meaningOf (boards J) (t p) z
  rw [r,w]
  exact signs_apart h.2

theorem triple_test (J : Band) : ∃ b, Primrec b ∧ ∀ p, b p = true ↔ TriplePromise J p := by
  have d := fixed_observed (boards J) (pad J) (larger J) (f := fun z : Trio => z.1) .fst
  have s := fixed_observed (boards J) (pad J) (larger J) (f := fun z : Trio => z.2.1) (fstP .snd)
  have t := fixed_observed (boards J) (pad J) (larger J) (f := fun z : Trio => z.2.2) (sndP .snd)
  have h := known_rec (known_and (included_rec (observed_or s t) d)
    (included_rec s (observed_neg t)))
  refine ⟨_,h,fun p => ?_⟩
  simp only [Bool.and_eq_true,included_exact]
  rfl

theorem no_separation (J : Band) :
    ∃ p, PairPromise J p ∧ ¬ SeparationProblem (boards J) J p := by
  let x : Presentation (fun t : Board J => W (J := up J) t) := forgetBand (fixedGame (up J))
  let p := (number (boards J) x,number (boards J) (negatePresentation x))
  refine ⟨p,?_,?_⟩
  · simp [PairPromise,p,meaning_number]
  · simp only [SeparationProblem,p,meaning_number]
    rintro ⟨L,h,s,t⟩
    exact strictness J (iff_language h fun u =>
      ⟨fun l => Classical.byContradiction fun v => t u v l,s u⟩)

theorem partition_to_separation (width : 3 ≤ J.width) :
    ∃ f : Trio → Duo, Computable f ∧ (∀ p, PairPromise J (f p)) ∧
      ∀ p, TripleYes J p ↔ SeparationProblem (boards J) J (f p) := by
  obtain ⟨f,h,e⟩ := signed_pair J
  obtain ⟨v,c,k⟩ := triple_test J
  obtain ⟨u,a,b⟩ := no_separation J
  refine ⟨_,c.to_comp.cond h (.const u),fun p => ?_,fun p => ?_⟩
  · cases q : v p
    · exact a
    · exact (e p ((k p).mp q)).2.2.2
  · cases q : v p
    · have n : ¬ TriplePromise J p := by rw [← k,q]; simp
      exact iff_of_false (fun y => n y.1) b
    · have g := (k p).mp q
      obtain ⟨_,l,r,_⟩ := e p g
      simp only [TripleYes,g,true_and,Bool.cond_true,SeparationProblem,l,r]
      exact (signs_partition width g.1).symm

theorem signed_lower (width : 3 ≤ J.width) :
    TripleYes J ≤₀ SeparationProblem (boards J) J := by
  obtain ⟨f,c,_,e⟩ := partition_to_separation width
  exact ⟨f,c,e⟩

end Effective
end Index
