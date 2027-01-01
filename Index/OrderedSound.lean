module
public import Index.OrderedGraft
public import Index.OrderedJudge
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
def leafValue (D S T : Page K W → Prop) (u : Page K W) (i : Bool) :=
  D u ∧ (S u → i = true) ∧ (T u → i = false)

def witnessAt (e : Edges X) (l : X → Ink K W) (D S T : Page K W → Prop) (x : X) (i : Bool) :=
  ∃ t, Resolution e x t ∧ ∃ v : Term K D, render (stamps K W) v = l ∘ t ∧ Values S T v i

variable {D S N : Page K W → Prop} {strict : Prop} {Y : X → Bool → Prop}

theorem attach_witness {y : X} {t : Tree X} (m : FullEdges e) (a : Entire e l D x)
    (r : e false x y) (h : Resolution e y t) (v : Term K D)
    (w : render (stamps K W) v = header (stamps K W) (l x) (l ∘ t)) {i : Bool} (b : Values S N v i) :
    witnessAt e l D S N x i := by
  obtain ⟨s,k,c⟩ := wrap_res m a r h
  exact ⟨s,k,v,w.trans c.symm,b⟩

def played (e : Edges X) (l : X → Ink K W) (D S N : Page K W → Prop) (b : Bool)
    (x : X) (i : Bool) :=
  ∃ t, Resolution e x t ∧ ∃ (g : Board (up K)) (f : Tree (Term K D)),
    encode (termLayout (stamps K W)) (fun u => (g u,render (stamps K W) (f u))) = l ∘ t ∧
      Values S N (.call b g f) i

theorem play_witness (m : FullEdges e) (a : Inside e l D x) (b : Bool) (d : X → Bool)
    (go : ∀ t, Resolution e x t → ∀ u, ∃ y, e true (t (slot u)) y ∧
      witnessAt e l D S N y (d (t (slot u)))) :
    played e l D S N b x (decide (verdict e x b (boardMark ∘ l) d)) := by
  obtain ⟨t,r,w⟩ := verdict_real (e := e) m x b (boardMark ∘ l) d
  choose y j z k f c p using go t r
  have res : Resolution e x (graft t z) :=
    graft_valid r z (fun u => by rw [(k u).1]; exact j u)
      (fun u => (k u).1.symm ▸ k u)
  obtain ⟨f',m,h⟩ := inside_info a res
  have eq : f' = f := by
    funext u
    apply decoded_term
    rw [m,graft_side,c]
  subst f'
  have same : skeleton (boardMark ∘ l ∘ graft t z) = skeleton (boardMark ∘ l ∘ t) :=
    funext fun u => congrArg (boardMark ∘ l) (graft_top t z u)
  rw [same] at h
  exact ⟨_,res,_,f,h,fun u => d (t (slot u)),p,w.trans decide_eq_true_iff.symm⟩

theorem resolve_game (m : FullEdges e) (a : Inside e l D x) (C : Guides K J) (b : Bool)
    (go : ∀ t, Resolution e x t → ∀ u y, e true (t (slot u)) y →
      FitsAnswer strict (Y y) (witnessAt e l D S N y)) :
    FitsAnswer strict (fun i => audition (C (b,i)) e (boardMark ∘ l) (voteAt e Y true) x)
      (played e l D S N b x) := by
  let V := fun p => ∃ t, Resolution e x t ∧ ∃ u, t (slot u) = p
  have oneBit (p) (v : V p) : FitsAnswer strict (voteAt e Y true p)
      (fun i => ∃ y, e true p y ∧ witnessAt e l D S N y i) := by
    obtain ⟨t,r,u,rfl⟩ := v
    exact gather_answer (Y := Y) (R := witnessAt e l D S N) (m _ true) (go t r u)
  have pick (p) : ∃ i, V p → voteAt e Y true p i ∧
      (strict → ∀ j, voteAt e Y true p j → j = i) ∧
      ∃ y, e true p y ∧ witnessAt e l D S N y i := by
    by_cases k : V p
    · obtain ⟨i,r⟩ := oneBit p k
      exact ⟨_,fun _ => r⟩
    exact ⟨false,fun h => (k h).elim⟩
  choose d h using pick
  have seen (t) (r : Resolution e x t) (u) : V (t (slot u)) := ⟨_,r,u,rfl⟩
  refine ⟨decide (verdict e x b (boardMark ∘ l) d),audition_complete _ m _ d
      (fun t r u => (h _ (seen t r u)).1) decide_eq_true_iff.symm,?_,
      play_witness m a b d (fun t r u => (h _ (seen t r u)).2.2)⟩
  intro hard i win
  have f := audition_sound (C (b,i)) m (voteAt e Y true) d (x := x) (l := boardMark ∘ l)
    (fun t r u j => ⟨(h _ (seen t r u)).2.1 hard j,fun z => z.symm ▸ (h _ (seen t r u)).1⟩) win
  exact Bool.eq_iff_iff.mpr (f.symm.trans decide_eq_true_iff.symm)

variable {T : Bool → Type} (B : ∀ i, Test J (Ink K W) (T i)) (q : ∀ i, T i)
    (m : ∀ i, SerialProof.Mode J (T i)) (C : Guides K J)

def LeafRule (e : Edges X) (l : X → Ink K W) (strict : Prop) (D S N : Page K W → Prop) :=
  ∀ y, (∀ t, Resolution e y t → D (l ∘ t)) →
    FitsAnswer strict (fun i => Win (mixed e l (B i) (m i)) true (y,q i))
      (fun i => ∃ t, Resolution e y t ∧ leafValue D S N (l ∘ t) i)

theorem answer_correct (full : FullEdges e) (leaf : LeafRule B q m e l strict D S N)
    (a : Entire e l D x) :
    FitsAnswer strict (answer B q m C e l x) (witnessAt e l D S N x) := by
  let Y := answer B q m C e l
  suffices ∀ x, Entire e l D x → FitsAnswer strict (Y x) (witnessAt e l D S N x) from this x a
  intro z h
  refine raw_induction full h (fun y => Entire e l D y →
    FitsAnswer strict (Y y) (witnessAt e l D S N y)) ?_ h
  intro y ih r
  obtain ⟨t,v⟩ := pick_tree full y
  obtain ⟨w,c⟩ := r t v
  have head := congrFun c []
  rw [Function.comp_apply,v.1] at head
  cases w with
  | leaf w =>
    have tag : l y = (stamps K W).leaf := head.symm
    have g := gather_answer (S := e false y)
      (Y := fun z i => Win (mixed e l (B i) (m i)) true (z,q i))
      (R := fun z i => ∃ f, Resolution e z f ∧ leafValue D S N (l ∘ f) i)
      (full _ _) (fun z j => leaf z (fun _ u => left_leaf full r tag j u))
    refine answer_map g (answer_leaf B q m C tag) ?_
    rintro i ⟨z,j,f,k,d,b⟩
    exact attach_witness full r j k (.leaf ⟨_,d⟩) (by rw [tag]; rfl) b
  | neg w =>
    have tag : l y = (stamps K W).neg := head.symm
    have g := gather_answer (Y := Y) (R := witnessAt e l D S N) (full y false) (strict := strict)
      (fun z j => by
        obtain ⟨u,k⟩ := pick_tree full z
        obtain ⟨s,d,p⟩ := res_left full j k
        have eq : s [false] = z := (congrFun p []).trans k.1
        rw [← eq]
        apply ih s d _ (Or.inl ⟨tag,rfl⟩)
        rw [eq]; exact left_neg full r tag j)
    obtain ⟨i,b,k,z,j,u,f,term,w',val⟩ := g
    refine ⟨!i,(answer_neg B q m C tag _).mpr (by rw [Bool.not_not]; exact b),?_,
      attach_witness full r j f (.neg term) (by rw [tag,render,w']) (by rw [Values,Bool.not_not]; exact val)⟩
    intro s i' d
    have e' := k s (!i') ((answer_neg B q m C tag _).mp d)
    rw [← e',Bool.not_not]
  | call b _ _ =>
    have tag : l y = (stamps K W).game b := head.symm
    have one (z) (j : e false y z) :
        FitsAnswer strict (fun i => audition (C (b,i)) e (boardMark ∘ l) (voteAt e Y true) z)
          (played e l D S N b z) := by
      have inner := left_game full r tag j
      apply resolve_game full inner
      intro s k u p f
      have valid := graft_one inner k u f
      obtain ⟨a',b'⟩ := pick_tree full p
      let F := fun w => if w = u then a' else subtree s (true::slot w)
      have res : Resolution e z (graft s F) := by
        apply graft_valid k
        · intro w
          unfold F
          split
          · subst w; rwa [b'.1]
          · exact k.2 _ _
        · intro w
          unfold F
          split
          · exact b'.1.symm ▸ b'
          · exact res_sub k _
      obtain ⟨o,d,t'⟩ := res_left full j res
      have eq : o ((true::slot u) ++ [false]) = p := by
        change subtree (subtree o [false]) (true::slot u) [] = _
        rw [t',graft_side]
        simpa only [F,ite_true] using b'.1
      have good := ih o d _ (Or.inr ⟨b,u,tag,rfl⟩)
      rw [eq] at good
      exact good valid
    have g := gather_answer (Y := fun z i => audition (C (b,i)) e (boardMark ∘ l) (voteAt e Y true) z)
      (R := played e l D S N b) (full y false) one
    refine answer_map g (answer_call B q m C tag) ?_
    rintro i ⟨z,j,s,k,G,f,u,v⟩
    exact attach_witness full r j k (.call b G f) (by rw [tag,render,u]) v

end OrderedGraph
end Index
