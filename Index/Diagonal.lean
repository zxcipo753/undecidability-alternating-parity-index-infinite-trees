module
public import Index.Tests
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {Q : Type} {b : Bool}

inductive Expr (J : Band) (Q : Type) where
  | const : Bool → Expr J Q
  | atom : Atom J Q → Expr J Q
  | fork : Bool → (Bool → Expr J Q) → Expr J Q

def value (P : Atom J Q → Prop) : Expr J Q → Prop
  | .const a => a = true
  | .atom z => P z
  | .fork a f => chooseAt a (fun e => value P (f e))

def big (a : Bool) : List (Expr J Q) → Expr J Q
  | [] => .const (!a)
  | h::t => .fork a (fun i => if i then h else big a t)

theorem any_value (P : Atom J Q → Prop) (l : List (Expr J Q)) :
    value P (big true l) ↔ ∃ e ∈ l, value P e := by
  induction l with
  | nil => simp [value,big]
  | cons x l ih =>
    simp [big,value,chooseAt,ih,or_comm]

theorem all_value (P : Atom J Q → Prop) (l : List (Expr J Q)) :
    value P (big false l) ↔ ∀ e ∈ l, value P e := by
  induction l with
  | nil => simp [value,big]
  | cons x l ih =>
    simp [big,value,chooseAt,ih,and_comm]

variable [Fintype Q]
abbrev Machine (J : Band) (Q : Type) := Test J (Letter J) Q

noncomputable def syntaxOf (B : Machine J Q) (q : Q) (a : Letter J) : Expr J Q :=
  big true ((Finset.univ.toList.filter (fun S => decide (B.delta q a S))).map
    fun S => big false ((Finset.univ.toList.filter (fun z => decide (S z))).map Expr.atom))

theorem exists_map {X Y : Type} (l : List X) (f : X → Y) (P : Y → Prop) :
    (∃ y ∈ l.map f, P y) ↔ ∃ x ∈ l, P (f x) := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,p⟩
    exact ⟨x,h,p⟩
  · rintro ⟨x,h,p⟩
    exact ⟨_,⟨x,h,rfl⟩,p⟩

theorem syntax_exact (B : Machine J Q) (q : Q) (a : Letter J) (P : Atom J Q → Prop) :
    value P (syntaxOf B q a) ↔ B.delta q a P := by
  simp only [syntaxOf,any_value,exists_map,List.mem_filter,Finset.mem_toList,
    Finset.mem_univ,true_and,decide_eq_true_eq,all_value,List.forall_mem_map,value]
  exact ⟨fun ⟨S,h,t⟩ => B.mono _ _ _ _ t h,fun h => ⟨P,h,fun _ => id⟩⟩

theorem base_lt (J : Band) : 0 < J.width :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) J.both

def base (J : Band) : Color J := ⟨0,base_lt J⟩

def sink (J : Band) (a : Bool) : Color J :=
  if EvenP J.lo = a then base J else ⟨1,by have := J.both; omega⟩

theorem sink_color (a : Bool) : EvenP (color J (sink J a)) = a := by
  unfold sink
  split
  · exact ‹EvenP J.lo = a›
  · change EvenP (J.lo+1) = a
    rw [parity_succ]
    revert ‹EvenP J.lo ≠ a›
    cases EvenP J.lo <;> cases a <;> decide

def label : Expr J Q → Letter J
  | .const a => (true,sink J a)
  | .atom z => (true,z.2.2)
  | .fork a _ => (a,base J)

noncomputable def entry (B : Machine J Q) (g : Board J) (x : Pos Q) :=
  (x.1,syntaxOf B x.2 (g x.1))

noncomputable def tick (B : Machine J Q) (g : Board J) (u : Addr) (e : Bool) :
    Expr J Q → Addr × Expr J Q
  | .const a => (u,.const a)
  | .atom z => entry B g (z.1::u,z.2.1)
  | .fork _ f => (u,f e)

-- The root is a delay. Each subsequent vertex stores a formula cursor.
noncomputable def cursor (B : Machine J Q) (q : Q) (g : Board J) : Addr → Addr × Expr J Q
  | [] => ([],.const true)
  | [_] => entry B g ([],q)
  | e::d::u => let r := cursor B q g (d::u); tick B g r.1 e r.2

theorem short (B : Machine J Q) (q : Q) (g : Board J) (d : Bool) (u : Addr) :
    (cursor B q g (d::u)).1.length ≤ u.length := by
  induction u generalizing d with
  | nil => exact le_rfl
  | cons i u ih =>
    rw [cursor]
    have l := ih i
    generalize cursor B q g (i::u) = r at l ⊢
    obtain ⟨v,f⟩ := r
    cases f <;> simp [tick,entry] at * <;> omega

theorem causal (B : Machine J Q) (q : Q) (g h : Board J) (u : Addr)
    (eq : ∀ v : Addr, v.length < u.length → g v = h v) :
    cursor B q g u = cursor B q h u := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    cases u with
    | nil => simp only [cursor,entry,eq [] (by simp)]
    | cons d u =>
      have l := short B q h d u
      have a := ih (fun v hv => eq v (by simp at *; omega))
      rw [cursor,cursor,a]
      generalize cursor B q h (d::u) = r at l ⊢
      obtain ⟨v,f⟩ := r
      cases f with
      | const => rfl
      | fork => rfl
      | atom z =>
        have b := eq (z.1::v) (by simp at l ⊢; omega)
        simp only [tick,entry,b]

theorem feedback (B : Machine J Q) (q : Q) :
    ∃ g : Board J, ∀ u, g u = label (cursor B q g u).2 := by
  let F := fun (g : Board J) u => label (cursor B q g u).2
  let t : ℕ → Board J := Nat.rec (fun _ => (true,base J)) (fun _ => F)
  have stable : ∀ n m, n ≤ m → ∀ u : Addr, u.length < n → t n u = t m u := by
    intro n
    induction n with
    | zero => intro m _ u l; omega
    | succ n ih =>
      rintro (_|m) le u l
      · omega
      change F (t n) u = F (t m) u
      unfold F
      rw [causal B q (t n) (t m) u (fun v hv => ih _ (by omega) _ (by omega))]
  let g := fun u : Addr => t (u.length+1) u
  refine ⟨g,fun u => ?_⟩
  change F (t u.length) u = _
  unfold F
  rw [causal B q (t u.length) g u (fun v hv => (stable (v.length+1) u.length hv v (by omega)).symm)]



def holds (b : Bool) (P : Atom J Q → Prop) (e : Expr J Q) :=
  if b then value P e else ¬ value (fun i => ¬ P i) e

omit [Fintype Q] in
theorem fork_reply {P : Atom J Q → Prop} {V : Bool → Prop} {a : Bool} {f : Bool → Expr J Q}
    (p : holds b P (.fork a f)) (s : chooseAt (decide (a = !b)) V) :
    ∃ i, holds b P (f i) ∧ V i := by
  cases a <;> cases b <;> simp [holds,value,chooseAt] at * <;> tauto

theorem some_edge {g : Board J} (S : Region (board g) b) {u : Addr} (h : S.dom u) :
    ∃ i, S.edge u (color J (g u).2) (i::u) := by
  have t := board_move.mp (S.play _ h)
  unfold chooseAt at t
  split at t
  · exact t
  · exact ⟨false,t false⟩

variable {B : Machine J Q} {q : Q} {g : Board J}

theorem advance {u : Addr} (ne : u ≠ []) (i : Bool) :
    cursor B q g (i::u) = tick B g (cursor B q g u).1 i (cursor B q g u).2 := by
  cases u
  · contradiction
  · rw [cursor]

theorem no_sink (fix : ∀ u, g u = label (cursor B q g u).2)
    (S : Region (board g) (!b)) {u v : Addr} (ne : u ≠ []) (j : S.dom u)
    (atSink : cursor B q g u = (v,.const b)) : False := by
  let X := {w : Addr // w ≠ [] ∧ S.dom w ∧ cursor B q g w = (v,.const b)}
  let E := fun (w : X) k (y : X) => S.edge w k y ∧ k = color J (sink J b)
  have step : ∀ w, ∃ k y, E w k y := by
    intro w
    obtain ⟨i,e⟩ := some_edge S w.property.2.1
    have l := fix w
    rw [w.property.2.2] at l
    refine ⟨_,⟨i::w.val,List.cons_ne_nil _ _,S.stay _ _ _ e,?_⟩,e,?_⟩
    · rw [advance w.property.1,w.property.2.2]; rfl
    · rw [l]; rfl
  obtain ⟨p,c,_,path⟩ := chain E ⟨u,ne,j,atSink⟩ step
  have r := S.parity (fun i => (p i).val) c (fun i => (path i).1)
  have other : Good b c := ⟨_,⟨⟨0,fun i _ => (path i).2.le⟩,
    fun i => ⟨i,le_rfl,(path i).2⟩⟩,sink_color b⟩
  have := good_unique r other
  cases b <;> contradiction

theorem follow (fix : ∀ u, g u = label (cursor B q g u).2)
    (S : Region (board g) (!b)) (P : Atom J Q → Prop) (v : Addr)
    (e : Expr J Q) (h : holds b P e) (u : Addr) (ne : u ≠ []) (j : S.dom u)
    (atPiece : cursor B q g u = (v,e)) :
    ∃ (z : Atom J Q) (w : Addr), P z ∧ w ≠ [] ∧ S.dom w ∧
      cursor B q g w = entry B g (z.1::v,z.2.1) ∧ Route S.edge u (color J z.2.2) w := by
  induction e generalizing u with
  | const a =>
    have eq : a = b := by cases a <;> cases b <;> simp [holds,value] at *
    subst a
    exact False.elim (no_sink fix S ne j atPiece)
  | atom z =>
    have p : P z := by cases b <;> simpa [holds,value] using h
    obtain ⟨i,l⟩ := some_edge S j
    refine ⟨z,i::u,p,List.cons_ne_nil _ _,S.stay _ _ _ l,?_,?_⟩
    · rw [advance ne,atPiece]; rfl
    · rw [fix u,atPiece] at l
      exact one l
  | fork a f ih =>
    have r := board_move.mp (S.play _ j)
    rw [fix u,atPiece] at r
    obtain ⟨i,t,m⟩ := fork_reply h r
    obtain ⟨z,w,p,l,s,d,path⟩ := ih i t (i::u) (List.cons_ne_nil _ _) (S.stay _ _ _ m)
      (by rw [advance ne,atPiece]; rfl)
    exact ⟨z,w,p,l,s,d,prepend m path (Nat.le_add_right J.lo _)⟩



theorem incompatible (fix : ∀ u, g u = label (cursor B q g u).2)
    (a : Win (run B g) b ([],q)) (s : Win (board g) (!b) []) : False := by
  obtain ⟨R,p⟩ := a
  obtain ⟨S,t⟩ := s
  let X := {z : Pos Q × Addr // R.dom z.1 ∧ z.2 ≠ [] ∧ S.dom z.2 ∧
    cursor B q g z.2 = entry B g z.1}
  let E := fun (z : X) k (w : X) => R.edge z.val.1 k w.val.1 ∧ Route S.edge z.val.2 k w.val.2
  obtain ⟨i,m⟩ := some_edge S t
  let start : X := ⟨(([],q),[i]),p,List.cons_ne_nil _ _,S.stay _ _ _ m,rfl⟩
  have step : ∀ z, ∃ k w, E z k w := by
    rintro ⟨⟨⟨u,r⟩,v⟩,j,l,d,f⟩
    let P := exits J u (R.edge (u,r))
    have h : holds b P (syntaxOf B r (g u)) := by
      have e := R.play _ j
      unfold holds
      split
      · exact (syntax_exact _ _ _ _).mpr (by simp only [Move,‹b = true›,ite_true] at e; exact e)
      · rw [syntax_exact]
        simp only [Move,ite_eq_right ‹¬ b = true›] at e
        exact e
    obtain ⟨a,w,o,n,y,e,path⟩ := follow fix S P u _ h v l d f
    exact ⟨color J a.2.2,⟨((a.1::u,a.2.1),w),R.stay _ _ _ o,n,y,e⟩,o,path⟩
  obtain ⟨p,c,_,path⟩ := chain E start step
  have h := good_unique (R.parity (fun i => (p i).val.1) c (fun i => (path i).1))
    (route_parity S.parity (fun i => (p i).val.2) c (fun i => (path i).2))
  cases b <;> contradiction

theorem diagonal (B : Machine J Q) (q : Q) : ∃ g, Accept B q g ↔ W g := by
  obtain ⟨g,fix⟩ := feedback B q
  refine ⟨g,fun p => (determined (board_bound g) []).resolve_right (incompatible fix p),?_⟩
  intro t
  exact (determined (run_bound B g) ([],q)).resolve_right (fun h => incompatible fix h t)

theorem no_complement (J : Band) : ¬ Recognizes J (fun g : Board J => ¬ W g) := by
  rintro ⟨Q,inst,B,q,e⟩
  obtain ⟨g,h⟩ := diagonal B q
  exact iff_not_self (h.symm.trans (e g))

-- Lemma 2.1
theorem strictness (J : Band) : ¬ Recognizes J (fun g : Board (up J) => W g) := by
  rintro ⟨Q,inst,B,q,e⟩
  apply no_complement J
  exact ⟨Q,inst,pull B (fun a : Letter J => (!a.1,a.2)),q,
    fun g => (e (dualGame g)).trans (dual_iff g)⟩

end Index
