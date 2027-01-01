module
public import Index.BinaryDevice
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

def parse (J : Band) (p : Trio) : RawTriple :=
  let get := tableData (alphabet (boards J))
  (get p.1,get p.2.1,get p.2.2)

theorem parse_rec (J : Band) : Primrec (parse J) :=
  ((table_rec _).comp .fst).pair (((table_rec _).comp (fstP .snd)).pair
    ((table_rec _).comp (sndP .snd)))

theorem parse_cover {p : Trio} (h : ValidCover J p) :
    ∃ c : Instance J, parse J p = data c ∧ (CoverProblem (boards J) J p ↔ yes c) := by
  obtain ⟨⟨u,b,k⟩,⟨⟨z,y,r,s⟩,d⟩,a⟩ := h
  let v : Twins (Letter J) := fun i => if i then z else y
  have eu : meaningOf (boards J) p.1 = language (boards J) u := by
    funext t; simp [meaningOf,b]
  have ev : (fun i => meaningOf (boards J) (sides p.2 i)) =
      (fun i => language (boards J) (v i)) := by
    funext i t
    cases i <;> simp [v,sides,meaningOf,r,s]
  have sub : ∀ i t, language (boards J) (v i) t → language (boards J) u t := by
    rw [← eu]
    intro i t
    have e := congrFun ev i
    exact (congrFun e t) ▸ a i t
  have dis : ∀ t, language (boards J) (v false) t → ¬ language (boards J) (v true) t := by
    intro t
    have e : meaningOf (boards J) p.2.1 t = language (boards J) (v false) t :=
      congrFun (congrFun ev false) t
    have g : meaningOf (boards J) p.2.2 t = language (boards J) (v true) t :=
      congrFun (congrFun ev true) t
    rw [← e,← g]
    exact fun l w => d t w l
  refine ⟨⟨u,v,k,sub,dis⟩,?_,?_⟩
  · simp only [parse,parse_ok,b,r,s]
    rfl
  · rw [CoverProblem,eu,ev]

theorem compile {L : Instance J → Tree Bool → Prop}
    (h : Family data (letterId listBool) K L) :
    ∃ f : Trio → ℕ, Primrec f ∧ ∀ p, ValidCover J p →
      AtBand K (f p) ∧ ∃ c : Instance J, meaningOf listBool (f p) = L c ∧
        (CoverProblem (boards J) J p ↔ yes c) := by
  obtain ⟨d,v⟩ := h
  refine ⟨_,(serialize_rec listBool K d).comp (parse_rec J),fun p u => ?_⟩
  obtain ⟨c,e,g⟩ := parse_cover u
  rw [e]
  have r := serialized listBool (v c)
  exact ⟨r.1,c,r.2,g⟩

theorem cover_to_binary (width : 3 ≤ J.width) :
    ∃ f : Trio → ℕ, Primrec f ∧ ∀ p, ValidCover J p →
      AtBand (larger J) (f p) ∧ AlternatingIndex (larger (up J)) (f p) ∧
      ¬ AlternatingIndex (up J) (f p) ∧
      (CoverProblem (boards J) J p ↔ AlternatingIndex J (f p)) := by
  obtain ⟨f,r,h⟩ := compile (target_ready width)
  refine ⟨f,r,fun p v => ?_⟩
  obtain ⟨a,c,e,k⟩ := h p v
  obtain ⟨i,b,t⟩ := target_spec width c
  unfold AlternatingIndex
  rw [e]
  exact ⟨a,t,b,k.trans i.symm⟩

theorem cover_to_npta (width : 3 ≤ J.width) :
    ∃ f : Trio → ℕ, Computable f ∧ ∀ p, ValidCover J p →
      (∃ d, readInput (f p) = some d) ∧
      (CoverProblem (boards J) J p ↔ NumericalIndex J (f p)) := by
  obtain ⟨f,r,h⟩ := cover_to_binary width
  obtain ⟨g,s,k⟩ := to_nondeterministic
  refine ⟨_,s.comp r.to_comp,fun p v => ?_⟩
  obtain ⟨d,a,e⟩ := k (f p)
  refine ⟨⟨_,a⟩,(h p v).2.2.2.trans ?_⟩
  simp [NumericalIndex,AlternatingIndex,a,e]

theorem npta_hard (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n,
      (∃ d, readInput (f n) = some d) ∧ (p n ↔ NumericalIndex J (f n)) := by
  obtain ⟨f,h,e⟩ := cover_hard width p hp
  obtain ⟨g,k,s⟩ := cover_to_npta width
  refine ⟨_,k.comp h,fun i => ?_⟩
  obtain ⟨v,u⟩ := e i
  exact ⟨(s _ v).1,u.trans (s _ v).2⟩

def Complete (P : ℕ → Prop) :=
  REPred P ∧ (∀ p : ℕ → Prop, REPred p → p ≤₀ P) ∧ ¬ ComputablePred P

theorem main_theorem (width : 3 ≤ J.width) : Complete (NumericalIndex J) := by
  have hard : ∀ p : ℕ → Prop, REPred p → p ≤₀ NumericalIndex J := by
    intro p hp
    obtain ⟨f,r,h⟩ := npta_hard width p hp
    exact ⟨f,r,fun i => (h i).2⟩
  exact ⟨numerical_index_re J,hard,hard_undecidable hard⟩

theorem first_interval : Complete (NumericalIndex ⟨0,3,by decide⟩) :=
  main_theorem le_rfl

theorem alternating_complete (width : 3 ≤ J.width) : Complete (AlternatingIndex J) := by
  have hard := fun p h => ((main_theorem width).2.1 p h).trans (index_equiv J).1
  exact ⟨alternating_re _ _,hard,hard_undecidable hard⟩

def WidthPromise (J : Band) (z : Duo) :=
  AtBand (larger J) z.1 ∧ AtBand (larger (up J)) z.2 ∧
  meaningOf listBool z.1 = meaningOf listBool z.2 ∧ ¬ AlternatingIndex (up J) z.1 ∧
  (Minimum (meaningOf listBool z.1) J.width ∨ Minimum (meaningOf listBool z.1) (J.width+1))

theorem width_hard (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ g : ℕ → Duo, Computable g ∧ ∀ n, WidthPromise J (g n) ∧
      (p n ↔ Minimum (meaningOf listBool (g n).1) J.width) ∧
      (¬ p n ↔ Minimum (meaningOf listBool (g n).1) (J.width+1)) := by
  obtain ⟨f,r,h⟩ := cover_hard width p hp
  obtain ⟨a,k,e⟩ := cover_to_binary width
  have v := fun i => e _ (h i).1
  obtain ⟨b,s,w⟩ := synthesize_band (k.to_comp.comp r) (fun i => (v i).2.1)
  refine ⟨_,(k.to_comp.comp r).pair s,fun i => ?_⟩
  obtain ⟨lo,_,no,c⟩ := v i
  obtain ⟨l,u⟩ := two_widths lo no
  have m := (h i).2.trans c
  exact ⟨⟨lo,(w i).1,(w i).2,no,(em _).imp l.mpr u.mpr⟩,
    m.trans l.symm,(not_congr m).trans u.symm⟩

theorem width_undecidable (width : 3 ≤ J.width) :
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z, WidthPromise J z →
      (D z ↔ Minimum (meaningOf listBool z.1) J.width) := by
  apply no_promised_decider
  intro p hp
  obtain ⟨f,h,e⟩ := width_hard width p hp
  exact ⟨f,h,fun i => ⟨(e i).1,(e i).2.1⟩⟩

theorem three_four :
    ¬ ∃ D : Duo → Prop, ComputablePred D ∧ ∀ z, WidthPromise ⟨0,3,by decide⟩ z →
      (D z ↔ Minimum (meaningOf listBool z.1) 3) := width_undecidable le_rfl

end Uniform
end Effective
end Index
