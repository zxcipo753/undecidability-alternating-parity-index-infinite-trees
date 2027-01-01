module
public import Index.RawInduction
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

theorem slot_cases (P : Addr → Prop) (root : ∀ u, P (slot u))
    (next : ∀ u, P (false::slot u)) (side : ∀ u v, P (v ++ true::slot u)) (w : Addr) :
    P w := by
  suffices ∀ v u, P (List.reverse v ++ slot u) by
    simpa [slot] using this w.reverse []
  intro v
  induction v using List.twoStepInduction with
  | nil => exact root
  | singleton d =>
    intro u
    cases d
    · exact next u
    · exact side u []
  | cons_cons d i v ih _ =>
    intro u
    cases d
    · simpa [slot] using ih (i::u)
    · simpa using side u (i::v).reverse

def graft (t : Tree X) (r : Tree (Tree X)) :=
  encode (⟨Prod.fst,fun z => z.2.1,fun z => z.2.2⟩ : Layout (X × X × Tree X) X)
    (fun u => (t (slot u),t (false::slot u),r u))

theorem graft_top (t : Tree X) (r : Tree (Tree X)) (u : Addr) :
    graft t r (slot u) = t (slot u) := encode_head _ _ _

theorem graft_mid (t : Tree X) (r : Tree (Tree X)) (u : Addr) :
    graft t r (false::slot u) = t (false::slot u) := encode_mid _ _ _

theorem graft_side (t : Tree X) (r : Tree (Tree X)) (u : Addr) :
    subtree (graft t r) (true::slot u) = r u := encode_side _ _ _

theorem graft_valid {t : Tree X} (h : Resolution e x t) (r : Tree (Tree X))
    (a : ∀ u, e true (t (slot u)) (r u [])) (w : ∀ u, Resolution e (r u []) (r u)) :
    Resolution e x (graft t r) := by
  have side (u v) : graft t r (v ++ true::slot u) = r u v := congrFun (graft_side t r u) v
  refine ⟨(graft_top t r []).trans h.1,slot_cases _ ?_ ?_ ?_⟩
  · intro u d
    rw [graft_top]
    cases d
    · rw [graft_mid]; exact h.2 _ _
    · rw [show graft t r (true::slot u) = r u [] from side u []]
      exact a _
  · intro u d
    rw [graft_mid,show d::false::slot u = slot (d::u) from rfl,graft_top]
    exact h.2 _ _
  · intro u v d
    rw [side,← List.cons_append,side]
    exact (w u).2 _ _

variable {D : Board J → Prop}

def Inside (e : Edges X) (l : X → Letter J) (D : Board J → Prop) (x : X) :=
  ∀ t, Resolution e x t → ∃ g : Board (up J), ∃ f : Tree (Term J D),
    encode (termLayout (tags J)) (fun u => (g u,render (tags J) (f u))) = l ∘ t

theorem inside_info (a : Inside e l D x) {t : Tree X} (h : Resolution e x t) :
    ∃ f : Tree (Term J D),
      (∀ u, render (tags J) (f u) = l ∘ subtree t (true::slot u)) ∧
      encode (termLayout (tags J)) (fun u => (skeleton (l ∘ t) u,render (tags J) (f u))) = l ∘ t := by
  obtain ⟨g,f,k⟩ := a _ h
  have eq : skeleton (l ∘ t) = g := by
    rw [← k]
    exact funext fun u => encode_head _ _ u
  refine ⟨f,fun u => ?_,by rw [eq]; exact k⟩
  change _ = subtree (l ∘ t) _
  rw [← k,encode_side]
  rfl

theorem graft_one (a : Inside e l D x) {t : Tree X} (h : Resolution e x t) (u : Addr)
    {y : X} (m : e true (t (slot u)) y) : Entire e l D y := by
  intro s r
  let f := fun v => if v = u then s else subtree t (true::slot v)
  have hv : Resolution e x (graft t f) := by
    apply graft_valid h
    · intro v
      unfold f
      split
      · subst v; rwa [r.1]
      · exact h.2 _ _
    · intro v
      unfold f
      split
      · exact r.1.symm ▸ r
      · exact res_sub h _
  obtain ⟨q,k,_⟩ := inside_info a hv
  exact ⟨q u,by simpa only [graft_side,f,ite_true] using k u⟩

theorem left_info (m : FullEdges e) (a : Entire e l D x) {y : X} (r : e false x y)
    {t : Tree X} (h : Resolution e y t) :
    ∃ v : Term J D, render (tags J) v = header (tags J) (l x) (l ∘ t) := by
  obtain ⟨s,b,w⟩ := res_left m r h
  obtain ⟨v,c⟩ := a s b
  have eq (v : Term J D) : render (tags J) v =
      header (tags J) (render (tags J) v []) (subtree (render (tags J) v) [false]) := by
    cases v <;> simp only [render,header,join_children,Bool.false_eq_true,ite_false] <;> rfl
  refine ⟨v,?_⟩
  have k := eq v
  rw [c] at k ⊢
  rw [Function.comp_apply,b.1,show subtree (l ∘ s) [false] = l ∘ t from
    congrArg (l ∘ ·) w] at k
  exact k

theorem left_leaf (m : FullEdges e) (a : Entire e l D x) (tag : l x = (tags J).leaf)
    {y : X} (r : e false x y) {t : Tree X} (h : Resolution e y t) : D (l ∘ t) := by
  obtain ⟨v,c⟩ := left_info m a r h
  rw [tag] at c
  cases v with
  | leaf z => exact (read_header c).2 ▸ z.property
  | neg => exact (Bool.false_ne_true (tag_inj (congrArg Prod.snd (read_header c).1.symm))).elim
  | call => exact (Bool.false_ne_true (congrArg Prod.fst (read_header c).1.symm)).elim

theorem left_neg (m : FullEdges e) (a : Entire e l D x) (tag : l x = (tags J).neg)
    {y : X} (r : e false x y) : Entire e l D y := by
  intro t h
  obtain ⟨v,c⟩ := left_info m a r h
  rw [tag] at c
  cases v with
  | neg v => exact ⟨v,(read_header c).2⟩
  | leaf => exact (Bool.false_ne_true (tag_inj (congrArg Prod.snd (read_header c).1))).elim
  | call => exact (Bool.false_ne_true (congrArg Prod.fst (read_header c).1.symm)).elim

theorem left_game (m : FullEdges e) (a : Entire e l D x) {b : Bool}
    (tag : l x = (tags J).game b) {y : X} (r : e false x y) : Inside e l D y := by
  intro t h
  obtain ⟨v,c⟩ := left_info m a r h
  rw [tag] at c
  cases v with
  | call _ g f => exact ⟨g,f,(read_header c).2⟩
  | leaf | neg => exact (Bool.false_ne_true (congrArg Prod.fst (read_header c).1)).elim

theorem wrap_res (m : FullEdges e) (a : Entire e l D x) {y : X} (r : e false x y)
    {t : Tree X} (h : Resolution e y t) :
    ∃ s, Resolution e x s ∧ l ∘ s = header (tags J) (l x) (l ∘ t) := by
  obtain ⟨s,b,w⟩ := res_left m r h
  obtain ⟨v,c⟩ := a s b
  obtain ⟨u,d⟩ := left_info m a r h
  have top : render (tags J) v =
      header (tags J) (render (tags J) v []) (subtree (render (tags J) v) [false]) := by
    cases v <;> simp only [render,header,join_children,Bool.false_eq_true,ite_false] <;> rfl
  rw [c,Function.comp_apply,b.1,show subtree (l ∘ s) [false] = l ∘ t from
    congrArg (l ∘ ·) w] at top
  exact ⟨s,b,top⟩

end SerialProof
end Index
