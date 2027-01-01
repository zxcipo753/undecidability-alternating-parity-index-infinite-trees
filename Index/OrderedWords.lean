module
public import Index.OrderedSound
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

def takeSet : Ink K W → Block W
  | .inl _ => none
  | .inr S => some S

def wordPath (e : Edges X) (l : X → Ink K W) := SerialProof.Path e (takeSet ∘ l)

theorem read_path {d : Display W} {t : Tree X} (h : Resolution e x t)
    (p : printWord K d = l ∘ t) : wordPath e l x d := by
  induction d generalizing x t with
  | nil =>
    apply SerialProof.Path.done
    rw [← h.1,Function.comp_apply,show l (t []) = _ from (congrFun p []).symm]
    rfl
  | cons a d ih =>
    apply SerialProof.Path.more _ (h.1 ▸ h.2 [] false : e false x (t [false]))
    · have eq := congrArg (fun y => subtree y [false]) p
      simp only [printWord,join_children,Bool.false_eq_true,ite_false] at eq
      exact ih (res_sub h [false]) eq
    · rw [← h.1,Function.comp_apply,show l (t []) = _ from (congrFun p []).symm]
      rfl

theorem path_real (m : FullEdges e) {d : Display W} (p : wordPath e l x d) :
    ∃ t, Resolution e x t ∧ ∀ b, printWord K b = l ∘ t → b = d := by
  induction p with
  | done u =>
    obtain ⟨t,r⟩ := pick_tree m _
    refine ⟨t,r,?_⟩
    rintro (_|⟨a,b⟩) h
    · rfl
    · have c := congrFun h []
      rw [Function.comp_apply,r.1] at c
      simp only [Function.comp_apply,← c] at u
      contradiction
  | more u v _ ih =>
    obtain ⟨t,r,a⟩ := ih
    obtain ⟨s,k,g⟩ := res_left m v r
    refine ⟨s,k,fun b h => ?_⟩
    have c := congrFun h []
    rw [Function.comp_apply,k.1] at c
    rw [Function.comp_apply,← c] at u
    cases b with
    | nil => contradiction
    | cons d b =>
      have f := congrArg (fun y => subtree y [false]) h
      simp only [printWord,join_children,Bool.false_eq_true,ite_false] at f
      rw [a _ (f.trans (congrArg (l ∘ ·) g)),Option.some.inj u]

theorem paths_end (m : FullEdges e)
    (p : ∀ t, Resolution e x t → ∃ d, printWord K d = l ∘ t) :
    SerialProof.Stops e (takeSet ∘ l) x := by
  let P := SerialProof.Stops e (takeSet ∘ l)
  have next (y : X) (i : Bool) : ∃ z, e i y z ∧ (i = false → ¬ P y → ¬ P z) := by
    by_cases h : i = false ∧ ¬ P y
    · obtain ⟨rfl,u⟩ := h
      by_contra bad
      apply u
      cases g : (takeSet ∘ l) y with
      | none => exact .done g trivial
      | some a => exact .more (S := e false y) g (fun _ => id) (fun z k =>
          Classical.byContradiction (fun n => bad ⟨z,k,fun _ _ => n⟩))
    obtain ⟨z,k⟩ := m y i
    exact ⟨z,k,fun j n => (h ⟨j,n⟩).elim⟩
  choose f k step using next
  let t := sprout x (fun _ => f)
  obtain ⟨d,a⟩ := p t ⟨rfl,fun _ _ => k _ _⟩
  suffices ∀ u, printWord K d = subtree (l ∘ t) u → P (t u) by
    exact this [] (by simpa [subtree,Function.comp_def,funext_iff] using a)
  clear a
  induction d with
  | nil =>
    intro u h
    exact .done (congrArg takeSet (congrFun h []).symm) trivial
  | cons r d ih =>
    intro u h
    by_contra n
    apply step _ false rfl n
    apply ih (false::u)
    have v := congrArg (fun z => subtree z [false]) h
    simpa only [printWord,join_children,Bool.false_eq_true,ite_false,descend_twice,List.cons_append,List.nil_append] using v

theorem scan_order {B : Scan (SerialProof.Slots W) Z} (h : upward B) :
    OrderedTest below (pull (wordScan J B) (takeSet (K := K))) := by
  rintro s (a|a) (b|b) g P
  · exact id
  · exact False.elim g
  · exact False.elim g
  · rintro ⟨u,v,w⟩
    refine ⟨u,fun q y => ?_,w⟩
    obtain ⟨r,k,z⟩ := v _ y
    exact ⟨_,k,h _ _ g r q z⟩

end OrderedGraph
end Index
