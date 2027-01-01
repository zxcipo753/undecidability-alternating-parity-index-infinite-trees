module
public import Index.LayerClosure
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
open Effective Effective.Uniform Compile
set_option maxHeartbeats 1800000
variable {J : Band} {A I Q V : Type} {S : I → Type}

theorem layers_queries [Fintype I] [Fintype Q] {B : Test (up J) (Signals A I) Q}
    {K : I → Tree A → Prop} (m : Index.MonotoneInput B) (q : Q) (h : ∀ i, Recognizes J (K i)) :
    Layers J (fun t => Accept B q (sample K t)) := by
  let C := pull B (fun x : Signals (Signals A I) I => (x.1.1,x.2))
  have p : Index.MonotoneInput C := fun s a => m s a.1
  let F := fun (i : I) (t : Tree (Signals A I)) => (t []).2 i
  have a (i : I) : Recognizes (up J) (F i) := root_letter _ (fun x : Signals A I => x.2 i)
  refine ⟨I,inferInstance,K,_,h,compile_queries p q a,fun t => ?_⟩
  change Accept B q (fun u => (t (slot u),fun i => K i (subtree t ([] ++ (true::slot u))))) ↔ _
  rfl

theorem layers_iff {L P : Tree A → Prop} (h : Layers J L) (w : ∀ t, L t ↔ P t) : Layers J P := by
  rwa [← funext (fun t => propext (w t))]

def principal (J : Band) : Test (up J) (Signals (Letter J) Request) Unit where
  delta _ z P := allow z.1.1 z.2 (fun i => P (i,(),z.1.2))
  mono _ _ _ _ h := allow_mono (fun _ => id) (fun _ => h _)

theorem layers_total {D : Type} {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    {C : Certificates A D V} (width : 3 ≤ J.width) (al : Listing A) (dl : Listing D)
    (x : FixedTable J U) (ok : ∀ i, FixedTable J (C.correct i))
    (dis : ∀ t, V false t → ¬ V true t) :
    Layers J (total (J := J) (listedDecode al dl U C)) := by
  let a := evenPair J width
  let d := wideCode al dl x ok
  let L := fun r (t : Board J) => answersWide U C (listedSide (bitList al dl) t) r
  let b := avoidBottom (bottomCode al dl x ok)
  let t := findTop (topCode al dl x ok)
  let path := fixedExpand requestList (listing (Phase J)) (guard_mono a) (guardRow a) none d
  have g := layers_queries (B := principal J) (K := L)
    (fun _ _ _ _ _ m => allow_mono m (fun _ => id)) () (fun i => fixed_language (d i))
  have z := (layers_pair (layers_leaf (fixed_language b))
    (layers_pair (layers_leaf (fixed_language t))
      (layers_pair (layers_leaf (fixed_language path)) g).1).2).1
  refine layers_iff z (fun y => ?_)
  let sides := fun u => listedSide (bitList al dl) (subtree y (true::slot u))
  let v := decode U C ∘ sides
  let f := ordinary ∘ v
  let g := skeleton y
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  change (N ∧ (P ∨ Accept (guard a) none (sample L y) ∧ Accept (principal J) () (sample L y))) ↔
    (N ∧ (P ∨ F g f))
  refine and_congr_right (fun h => ?_)
  by_cases z : P
  · exact iff_of_true (.inl z) (.inl z)
  simp only [z,false_or]
  have ans : ∀ u, (g u).1 = false → decode U C (sides u) = .letter (f u) := by
    intro u e
    change v u = .letter (ordinary (v u))
    cases k : v u with
    | bottom => exact False.elim (h u e k)
    | top => exact False.elim (z ⟨u,e,k⟩)
    | letter => rfl
  have good : Valid g f (fun u => adjusted (sample L y u).2) :=
    fun u h => (wide_table dis (ans u h)).1
  refine and_congr (path_test (even_adjacent width) good) ?_
  apply embed (mod_bound g f) (fun u => (u,())) (fun _ _ h => congrArg Prod.fst h) _ []
  intro u Y
  change legal (g u).1 (f u) (fun i => Y (priority g u) (i::u,())) ↔
    allow (g u).1 (answersWide U C (sides u)) (fun i => Y (color (up J) (g u).2) (i::u,()))
  cases h : (g u).1
  · exact ((wide_table dis (ans u h)).2 _).symm
  · rfl

theorem target_layers (width : 3 ≤ J.width) (c : Instance J) :
    Layers J (targetLang c) := by
  let u := sized (asPresentation (boards J) c.u) c.band
  let v := views (boards J) c.v
  have a := layers_total width (boards J) (evidenceList (boards J) v) u (evidenceTests width v) c.dis
  exact layers_tag (layers_binary (boards J) (pad J) a)
    ((binary_exact (boards J) (pad J) _ _).mpr (game_test J))

theorem target_measures (width : 3 ≤ J.width) (c : Instance J) :
    LocalAndChain J.width false (targetLang c) :=
  layers_exact (target_layers width c) (target_spec width c).2.1

end SyntaxCode
end Index
