module
public import Index.Observed
@[expose] public section
namespace Index
namespace Effective

variable {A I X : Type} [Primcodable X] {ι : I → X} {al : Listing A} {a : A}
    {J : Band} {n : I → ℕ} {rel : A → A → Bool} {r : ℕ → ℕ → Bool}

structure Trial (al : Listing A) (a : A) (J : Band) (rel : A → A → Bool)
    (r : ℕ → ℕ → Bool) (n : I → ℕ) where
  i : I
  m : Matrix J A (n i)
  q : Fin (n i)
  d : Raw
  ok : Reflects al a r d (candidate al rel m q)

abbrev trialCode (ι : I → X) (t : Trial al a J rel r n) := (ι t.i,t.d)

theorem trial_obs (hr : Primrec₂ r) (ι : I → X) :
    Observed al a (trialCode ι) (fun t : Trial al a J rel r n => candidate al rel t.m t.q) :=
  from_data hr ⟨Prod.snd,Primrec.snd,fun _ => rfl⟩ Trial.ok

theorem trial_pull {L : I → Tree A → Prop} {x : ∀ i, Presentation (L i)}
    (h : Observed al a ι x) :
    Observed al a (trialCode ι) (fun t : Trial al a J rel r n => x t.i) :=
  observed_pull h Trial.i ⟨Prod.fst,Primrec.fst,fun _ => rfl⟩

theorem trial_known {Y : Type} [Primcodable Y] {f : I → Y} (h : Known ι f) :
    Known (trialCode ι) (fun t : Trial al a J rel r n => f t.i) := by
  obtain ⟨g,u,e⟩ := h
  exact ⟨_,u.comp .fst,fun t => e t.i⟩

theorem candidate_rec (hn : Known ι n) {judge : I → Judge A}
    (e : ∀ x y, r (letterId al x) (letterId al y) = rel x y)
    (k : Known (trialCode ι) (fun t : Trial al a J rel r n =>
      judge t.i _ (candidate al rel t.m t.q))) :
    Known ι (fun i => candidateSearch al rel J (judge i) (n i)) := by
  obtain ⟨h,ph,eh⟩ := hn
  obtain ⟨b,pb,eb⟩ := k
  refine ⟨fun z => (trials (alphabet al) J (h z)).any fun d => b (z,d),
    anyP ((trials_rec _ _).comp ph) pb,fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [candidateSearch,eh,List.any_eq_true]
  constructor
  · rintro ⟨d,hd,u⟩
    obtain ⟨m,q,ok⟩ := trial_from al d hd
    exact ⟨m,(matrices _ _ _).all _,q,List.mem_finRange _,(eb ⟨i,m,q,d,ok r a rel e⟩).symm.trans u⟩
  · rintro ⟨m,_,q,_,u⟩
    exact ⟨_,trial_in al m q,(eb ⟨i,m,q,_,trial_reflects al a e m q⟩).trans u⟩

abbrev Ordinary (al : Listing A) (a : A) (J : Band) (n : I → ℕ) :=
  Trial al a J (Compile.same al) equalId n

theorem ordinary_rec (a : A) (hn : Known ι n) {judge : I → Judge A}
    (k : Known (trialCode ι) (fun t : Ordinary al a J n =>
      judge t.i _ (candidate al (Compile.same al) t.m t.q))) :
    Known ι (fun i => ordinarySearch al J (judge i) (n i)) :=
  candidate_rec hn (fun x y => by
    apply Bool.eq_iff_iff.mpr
    simp [equalId,(letter_inj al).eq_iff]) k

theorem index_rec {L : I → Tree A → Prop} {x : ∀ i, Presentation (L i)}
    (h : Observed al a ι x) (J : Band) (hn : Known ι n) :
    Known ι (fun i => indexSearch al J (x i) (n i)) := by
  unfold indexSearch
  apply ordinary_rec a hn
  exact same_rec (trial_obs equal_rec _) (trial_pull h)

theorem separate_rec {L N : I → Tree A → Prop} {x : ∀ i, Presentation (L i)}
    {y : ∀ i, Presentation (N i)} (h : Observed al a ι x)
    (k : Observed al a ι y) (J : Band) (hn : Known ι n) :
    Known ι (fun i => separateSearch al J (x i) (y i) (n i)) := by
  unfold separateSearch
  apply ordinary_rec a hn
  exact known_and (included_rec (trial_pull h) (trial_obs equal_rec _))
    (included_rec (trial_pull k) (observed_neg (trial_obs equal_rec _)))


theorem partition_rec {D L N : I → Tree A → Prop} {d : ∀ i, Presentation (D i)}
    {x : ∀ i, Presentation (L i)} {y : ∀ i, Presentation (N i)} {m : I → ℕ}
    (s : Observed al a ι d) (h : Observed al a ι x) (k : Observed al a ι y)
    (J : Band) (hn : Known ι n) (hm : Known ι m) :
    Known ι (fun i => partitionSearch al J (d i) (x i) (y i) (n i) (m i)) := by
  unfold partitionSearch pairSearch
  apply ordinary_rec a hn
  apply ordinary_rec a (trial_known hm)
  exact known_and (known_and
    (included_rec (trial_pull (trial_pull h)) (trial_pull (trial_obs equal_rec _)))
    (included_rec (trial_pull (trial_pull k)) (trial_obs equal_rec _)))
    (same_rec (observed_and (trial_pull (trial_pull s)) (trial_pull (trial_obs equal_rec _)))
      (observed_and (trial_pull (trial_pull s)) (observed_neg (trial_obs equal_rec _))))

theorem cover_rec {D : I → Tree A → Prop} {V : I → Bool → Tree A → Prop}
    {d : ∀ i, Presentation (D i)} {x : ∀ i b, Presentation (V i b)} {m : I → ℕ}
    (s : Observed al a ι d) (h : ∀ b, Observed al a ι (fun i => x i b))
    (J : Band) (hn : Known ι n) (hm : Known ι m) :
    Known ι (fun i => coverSearch al J (d i) (x i) (n i) (m i)) := by
  unfold coverSearch pairSearch
  apply ordinary_rec a hn
  apply ordinary_rec a (trial_known hm)
  exact known_and (known_and
    (same_rec (trial_pull (trial_pull s))
      (observed_or (trial_pull (trial_obs equal_rec _)) (trial_obs equal_rec _)))
    (included_rec (trial_pull (trial_pull (h false))) (observed_and (trial_pull
      (trial_obs equal_rec _)) (observed_neg (trial_obs equal_rec _)))))
    (included_rec (trial_pull (trial_pull (h true))) (observed_and (trial_obs equal_rec _)
      (observed_neg (trial_pull (trial_obs equal_rec _)))))

theorem positive_rec {L : I → Tree Bool → Prop} {x : ∀ i, Presentation (L i)}
    (h : Observed listBool false ι x) (J : Band) (hn : Known ι n) :
    Known ι (fun i => positiveSearch J (x i) (n i)) := by
  unfold positiveSearch
  let r := fun x y : ℕ => decide (x ≤ y)
  have e : ∀ x y, r (letterId listBool x) (letterId listBool y) = decide (x ≤ y) := by
    rintro (_|_) (_|_) <;> rfl
  have hr : Primrec₂ r := Primrec.nat_le.decide
  apply candidate_rec (a := false) hn e
  exact same_rec (trial_obs hr _) (trial_pull h)

end Effective
end Index
