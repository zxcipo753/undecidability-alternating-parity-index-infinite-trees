module
public import Index.DecoderTables
@[expose] public section
namespace Index
open scoped Classical
open Mark
variable {A D Q : Type} {J : Band}

noncomputable def listedLayout (o : Listing (Bit A D)) (l h : Board J) :
    Layout (Cell A D) (Letter J) where
  head _ := pad J
  mid _ := pad J
  side x := hub (pad J) (fun i => if x i then h else l) o.states

noncomputable def listedPack (o : Listing (Bit A D)) (l h : Board J) (s : Side A D) :=
  encode (listedLayout o l h) (tracks s)

theorem listed_roundtrip (o : Listing (Bit A D)) {l h : Board J} (lose : ¬ W l) (win : W h)
    (s : Side A D) : listedSide o (listedPack o l h s) = s := by
  have e (u : Addr) (i : Bit A D) :
      (sample (listedMarker o J) (listedPack o l h s) u).2 i ↔ tracks s u i := by
    change W (probe i o.states (subtree (encode _ _) (true::slot u))) ↔ _
    rw [encode_side]
    simp only [listedLayout,probe_hub _ _ _ _ (o.all i)]
    split <;> simp_all
  cases s
  simp only [listedSide]
  congr 1
  · funext u i; exact propext (e u (.inl i))
  · funext b u i; exact propext (e u (.inr (b,i)))

theorem listed_mono (o : Listing (Bit A D)) (B : Machine J Q) {l h : Board J}
    (pair : ∀ q, Accept B q l → Accept B q h) (s t : Side A D) (m : Extends s t)
    (q : Q) : Accept B q (listedPack o l h s) → Accept B q (listedPack o l h t) := by
  unfold listedPack
  rw [← collapse_exact,← collapse_exact]
  apply increasing
  rintro ⟨u,r⟩ P
  refine collapse_mono B (listedLayout o l h) (tracks s u) (tracks t u) rfl rfl ?_ r (exits J u P)
  apply hub_mono
  intro i z
  have inc : tracks s u i → tracks t u i := by
    cases i with
    | inl a => exact m.1 u a
    | inr b => exact m.2 b.1 u b.2
  by_cases a : tracks s u i
  · simp only [ite_eq_left a,ite_eq_left (inc a)]; exact id
  · simp only [ite_eq_right a]
    split
    · exact pair z
    · exact id

theorem listed_bare (o : Listing (Bit A D)) [Fintype Q] (B : Machine J Q) (q : Q) (l h : Board J) :
    Recognizes J (fun t : Tree A => Accept B q (listedPack o l h (bare D t))) := by
  refine ⟨Q,inferInstance,collapse B (reindex (listedLayout o l h) (single D)),q,fun t => ?_⟩
  rw [collapse_exact,encode_reindex]
  rfl

variable {U : Tree A → Prop} {V : Bool → Tree A → Prop}

theorem listed_four_sides (al : Listing A) (dl : Listing D)
    {I : Type} [Fintype I] {S : I → Type} [∀ i, Fintype (S i)]
    (C : Certificates A D V) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) (test : Recognizes J U) (no : ¬ Feasible J U V)
    (B : ∀ i, Machine J (S i)) :
    ∃ s : Mark → Board J, (∀ m, listedDecode al dl U C (s m) = .letter m) ∧
      ∀ m, Lower m → ∀ i j q, Accept (B j) q (s m) → Accept (B j) q (s (force i)) := by
  let _ := enumerated al
  let _ := enumerated dl
  let o := bitList al dl
  obtain ⟨l,h,lose,win,pair⟩ := simultaneous B
  let obs := fun (z : Sigma S) (s : Side A D) => Accept (B z.1) z.2 (listedPack o l h s)
  obtain ⟨s,eq,le⟩ := four_tracks C sub dis test no obs
    (fun z x y m => listed_mono o _ (pair z.1) x y m z.2)
    (fun z => listed_bare o (B z.1) z.2 l h)
  refine ⟨fun m => listedPack o l h (s m),?_,fun m a i j q => le m a i ⟨j,q⟩⟩
  intro m
  unfold listedDecode
  rw [listed_roundtrip _ lose win]
  exact eq m

-- All table data are obtained before the cover alternative is considered.
theorem effective_comparisons (width : 3 ≤ J.width) (al : Listing A) (u : FixedTable J U)
    (v : ∀ i, Presentation (V i)) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) :
    let dl := evidenceList al v
    let read := listedDecode (J := J) al dl U (evidenceSystem v)
    let ok := evidenceTests width v
    let f := fiberCode al dl u ok
    let b := bottomCode al dl u ok
    let a := topCode al dl u ok
    (∀ z t, Accept (f z).test (f z).start t ↔ read t = z) ∧
    (∀ t, Accept b.test b.start t ↔ read t ≠ .bottom) ∧
    (∀ t, Accept a.test a.start t ↔ read t = .top) ∧
    (Feasible J U V → ∃ L, (∀ i, Recognizes J (L i)) ∧ Suitable read L) ∧
    (¬ Feasible J U V → ∀ (I : Type) [Fintype I] (S : I → Type) [∀ i, Fintype (S i)]
      (B : ∀ i, Machine J (S i)),
      ∃ s : Mark → Board J, (∀ m, read (s m) = .letter m) ∧
        ∀ m, Lower m → ∀ i j q, Accept (B j) q (s m) → Accept (B j) q (s (force i))) := by
  intro dl read ok f b a
  refine ⟨fun z => (f z).spec,b.spec,a.spec,?_,fun no _ _ _ _ =>
    listed_four_sides al dl (evidenceSystem v) sub dis (fixed_language u) no⟩
  rintro ⟨Y,h,p⟩
  let y := fun i => Classical.choice (fixed_available (h i))
  let r := requestCode al dl u ok y
  exact ⟨_,fun i => ⟨_,enumerated (r i).states,(r i).test,(r i).start,fun _ => Iff.rfl⟩,
    computed_requests al dl u ok y p dis⟩

end Index
