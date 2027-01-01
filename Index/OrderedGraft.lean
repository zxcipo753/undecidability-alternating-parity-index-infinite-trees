module
public import Index.RawCover
public import Index.LoadedInk
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
def boardMark (a : Ink K W) : Letter K := castGame a

theorem read_header {i j : Ink K W} {u v : Page K W}
    (h : header (stamps K W) i u = header (stamps K W) j v) : i = j ∧ u = v := by
  have e := congrArg (fun t => subtree t [false]) h
  exact ⟨congrFun h [],by simpa only [header,join_children,Bool.false_eq_true,ite_false] using e⟩

def Entire (e : Edges X) (l : X → Ink K W) (D : Page K W → Prop) (x : X) :=
  ∀ t, Resolution e x t → Layouts K D (l ∘ t)

def branchAt (l : X → Ink K W) (x : X) (u : Addr) :=
  (l x = (stamps K W).neg ∧ u = [false]) ∨
  ∃ b v, l x = (stamps K W).game b ∧ u = (true::slot v) ++ [false]

theorem branch_ne {u : Addr} (h : branchAt l x u) : u ≠ [] := by
  rcases h with ⟨_,rfl⟩|⟨_,_,_,rfl⟩ <;> simp

theorem raw_induction {D : Page K W → Prop} (m : FullEdges e) (a : Entire e l D x)
    (P : X → Prop)
    (step : ∀ y, (∀ t, Resolution e y t → ∀ u, branchAt l y u → P (t u)) → P y) :
    P x := by
  have pick (y : X) : ∃ t, Resolution e y t ∧ ∃ u, ¬ P y → branchAt l y u ∧ ¬ P (t u) := by
    by_cases h : P y
    · obtain ⟨t,r⟩ := pick_tree m y
      exact ⟨t,r,[],fun k => (k h).elim⟩
    have n := mt (step y) h
    push Not at n
    obtain ⟨t,r,u,k,b⟩ := n
    exact ⟨t,r,u,fun _ => ⟨k,b⟩⟩
  choose f r w g using pick
  obtain ⟨t,k,F,z,p⟩ := steer f r w x
  obtain ⟨v,h⟩ := a t k
  suffices ∀ (q : Term K D) u, render (stamps K W) q = subtree (l ∘ t) u → F u → P (t u) by
    rw [← k.1]
    exact this v [] (by rw [h]; funext y; simp [subtree]) z
  intro q
  induction q with
  | leaf y =>
    intro u e' _
    by_contra n
    have tag : (stamps K W).leaf = l (t u) := congrFun e' []
    have v' := (g _ n).1
    rw [branchAt,← tag] at v'
    rcases v' with ⟨e'',_⟩|⟨_,_,e'',_⟩
    · exact Bool.false_ne_true (tag_inj (congrArg Prod.snd (Sum.inl.inj e'')))
    · exact Bool.false_ne_true (congrArg Prod.fst (Sum.inl.inj e''))
  | neg q ih =>
    intro u e' fr
    by_contra n
    have tag : (stamps K W).neg = l (t u) := congrFun e' []
    obtain ⟨s,bad⟩ := g _ n
    obtain ⟨fresh,next⟩ := p u fr (branch_ne s)
    rw [← next] at bad
    rw [branchAt,← tag] at s
    rcases s with ⟨_,j⟩|⟨_,_,j,_⟩
    · rw [j] at fresh bad
      have body := congrArg (fun v => subtree v [false]) e'
      simp only [render,header,join_children,Bool.false_eq_true,ite_false,descend_twice] at body
      exact bad (ih _ body fresh)
    · exact Bool.false_ne_true (congrArg Prod.fst (Sum.inl.inj j))
  | call b G q ih =>
    intro u e' fr
    by_contra n
    have tag : (stamps K W).game b = l (t u) := congrFun e' []
    obtain ⟨s,bad⟩ := g _ n
    obtain ⟨fresh,next⟩ := p u fr (branch_ne s)
    rw [← next] at bad
    rw [branchAt,← tag] at s
    rcases s with ⟨j,_⟩|⟨_,v,_,j⟩
    · exact Bool.false_ne_true (congrArg Prod.fst (Sum.inl.inj j.symm))
    rw [j] at fresh bad
    have body := congrArg (fun v => subtree v [false]) e'
    simp only [render,header,join_children,Bool.false_eq_true,ite_false,descend_twice] at body
    have side := congrArg (fun t => subtree t (true::slot v)) body
    simp only [encode_side,termLayout,descend_twice] at side
    exact bad (ih v _ (by rw [List.append_assoc]; exact side) fresh)

variable {D : Page K W → Prop}

def Inside (e : Edges X) (l : X → Ink K W) (D : Page K W → Prop) (x : X) :=
  ∀ t, Resolution e x t → ∃ g : Board (up K), ∃ f : Tree (Term K D),
    encode (termLayout (stamps K W)) (fun u => (g u,render (stamps K W) (f u))) = l ∘ t

theorem inside_info (a : Inside e l D x) {t : Tree X} (h : Resolution e x t) :
    ∃ f : Tree (Term K D),
      (∀ u, render (stamps K W) (f u) = l ∘ subtree t (true::slot u)) ∧
      encode (termLayout (stamps K W)) (fun u => (skeleton (boardMark ∘ l ∘ t) u,render (stamps K W) (f u))) = l ∘ t := by
  obtain ⟨g,f,k⟩ := a _ h
  have eq : skeleton (boardMark ∘ l ∘ t) = g := by
    rw [← k]
    exact funext fun u => by unfold skeleton; simp only [Function.comp_apply,encode_head]; rfl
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
    ∃ v : Term K D, render (stamps K W) v = header (stamps K W) (l x) (l ∘ t) := by
  obtain ⟨s,b,w⟩ := res_left m r h
  obtain ⟨v,c⟩ := a s b
  have eq (v : Term K D) : render (stamps K W) v =
      header (stamps K W) (render (stamps K W) v []) (subtree (render (stamps K W) v) [false]) := by
    cases v <;> simp only [render,header,join_children,Bool.false_eq_true,ite_false] <;> rfl
  refine ⟨v,?_⟩
  have k := eq v
  rw [c] at k ⊢
  rw [Function.comp_apply,b.1,show subtree (l ∘ s) [false] = l ∘ t from
    congrArg (l ∘ ·) w] at k
  exact k

theorem left_leaf (m : FullEdges e) (a : Entire e l D x) (tag : l x = (stamps K W).leaf)
    {y : X} (r : e false x y) {t : Tree X} (h : Resolution e y t) : D (l ∘ t) := by
  obtain ⟨v,c⟩ := left_info m a r h
  rw [tag] at c
  cases v with
  | leaf z => exact (read_header c).2 ▸ z.property
  | neg => exact (Bool.false_ne_true (tag_inj (congrArg Prod.snd (Sum.inl.inj (read_header c).1.symm)))).elim
  | call => exact (Bool.false_ne_true (congrArg Prod.fst (Sum.inl.inj (read_header c).1.symm))).elim

theorem left_neg (m : FullEdges e) (a : Entire e l D x) (tag : l x = (stamps K W).neg)
    {y : X} (r : e false x y) : Entire e l D y := by
  intro t h
  obtain ⟨v,c⟩ := left_info m a r h
  rw [tag] at c
  cases v with
  | neg v => exact ⟨v,(read_header c).2⟩
  | leaf => exact (Bool.false_ne_true (tag_inj (congrArg Prod.snd (Sum.inl.inj (read_header c).1)))).elim
  | call => exact (Bool.false_ne_true (congrArg Prod.fst (Sum.inl.inj (read_header c).1.symm))).elim

theorem left_game (m : FullEdges e) (a : Entire e l D x) {b : Bool}
    (tag : l x = (stamps K W).game b) {y : X} (r : e false x y) : Inside e l D y := by
  intro t h
  obtain ⟨v,c⟩ := left_info m a r h
  rw [tag] at c
  cases v with
  | call _ g f => exact ⟨g,f,(read_header c).2⟩
  | leaf | neg => exact (Bool.false_ne_true (congrArg Prod.fst (Sum.inl.inj (read_header c).1))).elim

theorem wrap_res (m : FullEdges e) (a : Entire e l D x) {y : X} (r : e false x y)
    {t : Tree X} (h : Resolution e y t) :
    ∃ s, Resolution e x s ∧ l ∘ s = header (stamps K W) (l x) (l ∘ t) := by
  obtain ⟨s,b,w⟩ := res_left m r h
  obtain ⟨v,c⟩ := a s b
  obtain ⟨u,d⟩ := left_info m a r h
  have top : render (stamps K W) v =
      header (stamps K W) (render (stamps K W) v []) (subtree (render (stamps K W) v) [false]) := by
    cases v <;> simp only [render,header,join_children,Bool.false_eq_true,ite_false] <;> rfl
  rw [c,Function.comp_apply,b.1,show subtree (l ∘ s) [false] = l ∘ t from
    congrArg (l ∘ ·) w] at top
  exact ⟨s,b,top⟩

theorem decoded_term : Function.Injective (render (stamps K W) (D := D)) := by
  intro x y h
  induction x generalizing y with
  | leaf x =>
    cases y with
    | leaf y => exact congrArg Term.leaf (Subtype.ext (read_header h).2)
    | neg =>
      have := tag_inj (congrArg Prod.snd (Sum.inl.inj (read_header h).1))
      contradiction
    | call => have := congrArg Prod.fst (Sum.inl.inj (read_header h).1); contradiction
  | neg x ih =>
    cases y with
    | leaf =>
      have := tag_inj (congrArg Prod.snd (Sum.inl.inj (read_header h).1))
      contradiction
    | neg y => exact congrArg Term.neg (ih (read_header h).2)
    | call => have := congrArg Prod.fst (Sum.inl.inj (read_header h).1); contradiction
  | call b g f ih =>
    cases y with
    | leaf => have := congrArg Prod.fst (Sum.inl.inj (read_header h).1); contradiction
    | neg => have := congrArg Prod.fst (Sum.inl.inj (read_header h).1); contradiction
    | call c k r =>
      obtain ⟨head,body⟩ := read_header h
      have bc : b = c := tag_inj (congrArg Prod.snd (Sum.inl.inj head))
      have gk : g = k := by
        funext u
        have a := congrFun body (slot u)
        rw [encode_head,encode_head] at a
        exact Sum.inl.inj a
      have fr : f = r := by
        funext u
        apply ih
        have a := congrArg (fun t => subtree t (true::slot u)) body
        rw [encode_side,encode_side] at a
        exact a
      rw [bc,gk,fr]

end OrderedGraph
end Index
