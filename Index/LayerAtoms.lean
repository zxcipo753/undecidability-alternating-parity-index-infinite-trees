module
public import Index.LayerComponents
public import Index.LayerFormulas
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
open Effective Effective.Uniform Compile
set_option maxHeartbeats 1800000
variable {J : Band} {A I Q V : Type} {S : I → Type}

variable {K : Band} {n : ℕ} {L H : Tree A → Addr → Prop}

theorem independent_and (a : Independent K n L) (b : Independent K n H) :
    Independent K n (fun t u => L t u ∧ H t u) := by
  intro W d
  obtain ⟨p,m,g,e⟩ := a W d
  obtain ⟨q,h,r,y⟩ := b W d
  refine ⟨.conj p q,⟨m,h⟩,fun w => not_or.mpr ⟨g w,r w⟩,fun t v => ?_⟩
  funext x
  apply propext
  rw [toTree,twins_and,e,y]

theorem independent_or (a : Independent K n L) (b : Independent K n H) :
    Independent K n (fun t u => L t u ∨ H t u) := by
  intro W d
  obtain ⟨p,m,g,e⟩ := a W d
  obtain ⟨q,h,r,y⟩ := b W d
  refine ⟨.disj p q,⟨m,h⟩,fun w => not_or.mpr ⟨g w,r w⟩,fun t v => ?_⟩
  funext x
  apply propext
  rw [toTree,twins_or,e,y]

theorem independent_letter (P : A → Prop) : Independent K n (fun t u => P (t u)) := by
  refine fun _ _ => ⟨.atom (fun x => decide (P x)),trivial,fun _ => id,fun t e => ?_⟩
  funext u
  exact propext decide_eq_true_iff

theorem independent_some [Fintype I] {F : I → Tree A → Addr → Prop} (h : ∀ i, Independent K n (F i)) :
    Independent K n (fun t u => ∃ i, F i t u) := by
  suffices ∀ s : Finset I, Independent K n (fun t u => ∃ i ∈ s, F i t u) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (independent_letter (K := K) (n := n) (fun _ : A => False))
  | insert i s _ ih => simpa using independent_or (h i) ih

theorem independent_all [Fintype I] {F : I → Tree A → Addr → Prop} (h : ∀ i, Independent K n (F i)) :
    Independent K n (fun t u => ∀ i, F i t u) := by
  suffices ∀ s : Finset I, Independent K n (fun t u => ∀ i ∈ s, F i t u) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (independent_letter (K := K) (n := n) (fun _ : A => True))
  | insert i s _ ih => simpa using independent_and (h i) ih

theorem all_nodes (p : Modal J A Empty) (r : numbered Empty.elim p) (t : Tree A) (u : Addr) :
    meaning t p Empty.elim u ↔ meaning (subtree t u) p Empty.elim [] := by
  let a := compileModal p Empty.elim r
  have h : run (closeGame a.machine) t = openRun a.machine t Empty.elim := by
    unfold openRun closeGame run
    congr 1
    funext z P
    have f : (fun v : Empty => (Empty.elim v : Nodes) z.1) = Empty.elim :=
      funext (fun v => v.elim)
    simp only [pull,labelled,f]
  rw [← compiled_modal a,← subtree_exact,h]
  exact Iff.of_eq (congrFun (a.correct _ _).symm _)

theorem independent_test [Fintype A] {P : Tree A → Prop}
    (c : Color J → Color K) (eq : ∀ i, color K (c i) = color J i)
    (h : Recognizes J P) : Independent K J.width (fun t u => P (subtree t u)) := by
  obtain ⟨p,r,e⟩ := to_modal h
  have y := (tree_number (ofTree p) Empty.elim).mp (by rwa [roundtrip])
  have a := ranked_blocks _ _ y Empty.elim (fun v => v.elim)
  intro W d
  obtain ⟨q,s,f,w,m⟩ := transform_blocks _ _ a c (fun i => congrArg EvenP (eq i))
    (fun x => x) (fun l => independent_letter (fun z => l z = true)) Empty.elim d (fun v => v.elim)
  refine ⟨q,s,fun v t => ?_,fun t b => ?_⟩
  · obtain ⟨v',_⟩ := w _ t
    exact v'.elim
  · have z : b ∘ (Empty.elim : Empty → W) = Empty.elim := funext fun v => v.elim
    rw [m,z,roundtrip]
    funext u
    exact propext ((all_nodes p r t u).trans (e _))


theorem independent_signal [Fintype A] [Fintype I] {R : I → Tree A → Prop}
    (h : ∀ i, Recognizes J (R i)) (l : Signals A I → Bool) :
    Independent (larger J) J.width (fun t u => l (observe R t u) = true) := by
  have tests (v : I → Prop) (i : I) :
      Independent (larger J) J.width (fun t u => v i ↔ R i (subtree t u)) := by
    by_cases a : v i
    · simpa [a] using independent_test (keep J) (fun _ => rfl) (h i)
    · simp only [a,false_iff]
      exact independent_test (bump J) (firstSpan J).exactColor (complement (h i))
  have z := independent_some (fun v : I → Prop =>
    independent_and (independent_letter (fun x => l (x,v) = true)) (independent_all (tests v)))
  convert z using 1
  funext t u
  exact propext ⟨fun a => ⟨_,a,fun _ => Iff.rfl⟩,fun ⟨v,a,d⟩ => by
    have e : v = (observe R t u).2 := funext fun i => propext (d i)
    subst v
    exact a⟩

theorem chains_layers {L : Tree Bool → Prop} (h : Layers J L) : ChainAt J.width false L := by
  obtain ⟨Y,f,K,H,k,hb,e⟩ := h
  obtain ⟨p,r,z⟩ := to_modal hb
  have y := (tree_number (ofTree p) Empty.elim).mp (by rwa [roundtrip])
  have a := ranked_blocks _ _ y Empty.elim (fun v => v.elim)
  obtain ⟨q,s,_,_,m⟩ := transform_blocks _ _ a (bump J)
    (fun i => congrArg EvenP ((firstSpan J).exactColor i)) (observe K)
    (independent_signal k) Empty.elim (Empty.elim : Depths Empty) (fun v => v.elim)
  refine ⟨_,q,s,by simp,funext fun t => ?_⟩
  have b : (Empty.elim : Env Empty) ∘ (Empty.elim : Empty → Empty) = Empty.elim :=
    funext fun v => v.elim
  unfold denotes
  rw [m,b,roundtrip]
  exact propext ((z _).trans (e _))

theorem layers_exact {L : Tree Bool → Prop} (h : Layers J L)
    (bad : ¬ Recognizes (up J) L) : LocalAndChain J.width false L :=
  ⟨local_layers h,chains_layers h,fun _ lt =>
    ⟨fun v => bad (ordinary_order.mpr (local_to_common v lt)),
      fun v => bad ((ordinary_def _).mp (def_of_chains v lt))⟩⟩

end SyntaxCode
end Index
