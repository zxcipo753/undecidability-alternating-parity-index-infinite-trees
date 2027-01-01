module
public import Index.MatrixPrograms
@[expose] public section
namespace Index
namespace Effective

variable {I K A : Type} {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
    {ι : I → X} {al : Listing A} {a : A} {L N : I → Tree A → Prop}
    {x : ∀ i, Presentation (L i)} {y : ∀ i, Presentation (N i)}

def Known (ι : I → X) (f : I → Y) := ∃ g : X → Y, Primrec g ∧ ∀ i, g (ι i) = f i

theorem known_id (ι : I → X) : Known ι ι := ⟨id,.id,fun _ => rfl⟩

theorem known_rec {f : X → Y} (h : Known id f) : Primrec f := by
  obtain ⟨g,hg,e⟩ := h
  exact hg.of_eq e

theorem known_pair {f : I → Y} {g : I → Z} (h : Known ι f) (k : Known ι g) :
    Known ι (fun i => (f i,g i)) := by
  obtain ⟨r,u,t⟩ := h
  obtain ⟨s,v,b⟩ := k
  exact ⟨_,u.pair v,fun i => Prod.ext (t i) (b i)⟩

theorem known_map {f : I → Y} (h : Known ι f) {g : Y → Z} (k : Primrec g) :
    Known ι (fun i => g (f i)) := by
  obtain ⟨r,u,t⟩ := h
  exact ⟨_,k.comp u,fun i => congrArg _ (t i)⟩

theorem known_and {f g : I → Bool} (h : Known ι f) (k : Known ι g) :
    Known ι (fun i => f i && g i) := known_map (known_pair h k) (Primrec.and.comp .fst .snd)

def Observed (al : Listing A) (a : A) (ι : I → X) {L : I → Tree A → Prop}
    (x : ∀ i, Presentation (L i)) :=
  Known ι (fun i => sizeOfTest (x i)) ∧
    ∃ b : X → Graph → Bool, Primrec₂ b ∧ ∀ i g, b (ι i) g = true ↔ L i (unfoldGraph al a g)

theorem from_data {r : ℕ → ℕ → Bool} (hr : Primrec₂ r) {d : I → Raw} (hd : Known ι d)
    (h : ∀ i, Reflects al a r (d i) (x i)) : Observed al a ι x := by
  obtain ⟨f,k,e⟩ := hd
  have sh : Primrec shape := by change Primrec (fun v => shape v); unfold shape; program
  exact ⟨⟨_,sh.comp k,fun i => (congrArg shape (e i)).trans (h i).1⟩,
    fun z => evaluate (alphabet al) (letterId al a) r (f z),
    ((evaluate_rec _ _ hr).comp (k.comp .fst) .snd).to₂,fun i g => by dsimp only; rw [e]; exact (h i).2 g⟩

theorem observed_pull (h : Observed al a ι x) (u : K → I) {κ : K → Y}
    (k : Known κ (fun j => ι (u j))) : Observed al a κ (fun j => x (u j)) := by
  obtain ⟨⟨s,hs,es⟩,b,hb,eb⟩ := h
  obtain ⟨f,hf,e⟩ := k
  exact ⟨⟨_,hs.comp hf,fun j => (congrArg s (e j)).trans (es _)⟩,
    fun z => b (f z),(hb.comp (hf.comp .fst) .snd).to₂,fun j g => by dsimp only; rw [e]; exact eb _ _⟩

theorem observed_neg (h : Observed al a ι x) :
    Observed al a ι (fun i => negatePresentation (x i)) := by
  obtain ⟨s,b,hb,eb⟩ := h
  have k : Primrec (fun v : Shape => (v.1,v.2.1+1,v.2.2)) := by program
  exact ⟨known_map s k,fun z g => !b z g,(Primrec.not.comp (hb.comp .fst .snd)).to₂,
    fun i g => by simp [eb,← Bool.not_eq_true]⟩

theorem observed_and (h : Observed al a ι x) (k : Observed al a ι y) :
    Observed al a ι (fun i => conjoin (x i) (y i)) := by
  obtain ⟨sx,b,hb,eb⟩ := h
  obtain ⟨sy,c,hc,ec⟩ := k
  have f : Primrec (fun v : Shape × Shape => (v.1.1+v.2.1+1, (0 : ℕ),
      v.1.2.1 + v.1.2.2 + (v.2.2.1 + v.2.2.2))) := by program
  refine ⟨?_,fun z g => b z g && c z g,(Primrec.and.comp (hb.comp .fst .snd)
    (hc.comp .fst .snd)).to₂,fun i g => by simp only [Bool.and_eq_true,eb,ec]⟩
  obtain ⟨d,u,e⟩ := known_map (known_pair sx sy) f
  refine ⟨d,u,fun i => ?_⟩
  let _ := enumerated (x i).states
  let _ := enumerated (y i).states
  rw [e]
  simp only [sizeOfTest,conjoin,count_eq,Fintype.card_option,Fintype.card_sum,unionBand]

theorem observed_or (h : Observed al a ι x) (k : Observed al a ι y) :
    Observed al a ι (fun i => disjoin (x i) (y i)) := by
  obtain ⟨s,b,hb,e⟩ := observed_neg (observed_and (observed_neg h) (observed_neg k))
  exact ⟨s,b,hb,fun i g => (e i g).trans (by tauto)⟩

theorem nonempty_rec (h : Observed al a ι x) :
    Known ι (fun i => hasTree al (x i)) := by
  obtain ⟨⟨f,hf,e⟩,b,hb,eb⟩ := h
  let m := fun z => witnessSize (f z).1 (f z).2.2
  have pm : Primrec m := witness_rec.comp (fstP hf) (sndP (sndP hf))
  refine ⟨fun z => (graphs al.states.length (m z)).any (b z),
    anyP ((graphs_rec _).comp pm) (hb.comp .fst .snd),fun i => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [has_tree,List.any_eq_true]
  constructor
  · rintro ⟨g,_,t⟩
    exact ⟨_,(eb i g).mp t⟩
  · intro v
    obtain ⟨t,u,r⟩ := bounded_tree (x i) v
    obtain ⟨g,hg,rfl⟩ := graph_complete al a _ t u
    exact ⟨g,by unfold m; rw [e]; exact hg,(eb i g).mpr r⟩

theorem included_rec (h : Observed al a ι x) (k : Observed al a ι y) :
    Known ι (fun i => included al (x i) (y i)) :=
  known_map (nonempty_rec (observed_and h (observed_neg k))) Primrec.not

theorem same_rec (h : Observed al a ι x) (k : Observed al a ι y) :
    Known ι (fun i => sameLanguage al (x i) (y i)) :=
  known_and (included_rec h k) (included_rec k h)

end Effective
end Index
