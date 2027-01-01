module
public import Index.SerialMarked

@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

theorem pick_tree (m : FullEdges e) (x : X) : ∃ t, Resolution e x t := by
  choose f h using m
  exact ⟨sprout x (fun _ => f),rfl,fun _ _ => h _ _⟩

theorem res_join {s t : Tree X} (a : e false x (s [])) (b : e true x (t []))
    (c : Resolution e (s []) s) (d : Resolution e (t []) t) :
    Resolution e x (joinAt x s t) := by
  refine ⟨rfl,?_⟩
  intro u i
  rw [← List.reverse_reverse u]
  generalize u.reverse = w
  cases w with
  | nil => cases i <;> simp [joinAt,a,b]
  | cons j w =>
    cases j
    · simpa [joinAt] using c.2 w.reverse i
    · simpa [joinAt] using d.2 w.reverse i

theorem res_sub {t : Tree X} (a : Resolution e x t) (u : Addr) :
    Resolution e (t u) (subtree t u) :=
  ⟨rfl,fun v i => a.2 (v ++ u) i⟩

theorem res_left (m : FullEdges e) {y : X} (a : e false x y)
    {t : Tree X} (r : Resolution e y t) :
    ∃ s, Resolution e x s ∧ subtree s [false] = t := by
  obtain ⟨z,b⟩ := m x true
  obtain ⟨u,c⟩ := pick_tree m z
  rw [← r.1] at a
  rw [← c.1] at b
  exact ⟨_,res_join a b (r.1.symm ▸ r) (c.1.symm ▸ c),by simp [join_children]⟩

def gather (b : Bool) (S P : A → Prop) :=
  if b then ∃ a, S a ∧ P a else ∀ a, S a → P a

theorem gather_map {S : A → Prop} {T : I → Prop} {f : A → I}
    (h : ∀ i, T i ↔ ∃ a, S a ∧ f a = i) (b : Bool) (P : I → Prop) :
    gather b T P ↔ gather b S (P ∘ f) := by
  cases b <;> simp [gather,h]

def flash (e : Edges X) (l : X → Letter J) (x : X) :=
  ∃ y, e false x y ∧ Win (choiceGame true e l (Index.direct J)) true (y,())

theorem flash_real (m : FullEdges e) (l : X → Letter J) (x : X) :
    ∃ t, e false x (t []) ∧ Resolution e (t []) t ∧ (W (l ∘ t) ↔ flash e l x) := by
  have test (t : Tree X) : Accept (Index.direct J) () (l ∘ t) ↔ W (l ∘ t) :=
    embed (board_bound _) (fun u => (u,())) (fun _ _ h => congrArg Prod.fst h)
      (fun _ _ => Iff.rfl) []
  have lin : LinearDirections (Index.direct J) := by
    intro q a P h
    refine ⟨fun _ => ((),a.2),choice_mono (fun _ w => ⟨w,rfl⟩) h⟩
  by_cases k : flash e l x
  · obtain ⟨y,a,w⟩ := k
    obtain ⟨t,r,h⟩ := choice_resolve m lin w
    exact ⟨t,r.1.symm ▸ a,r.1.symm ▸ r,iff_of_true ((test t).mp h) ⟨_,a,w⟩⟩
  obtain ⟨y,a⟩ := m x false
  obtain ⟨t,r⟩ := pick_tree m y
  exact ⟨t,r.1.symm ▸ a,r.1.symm ▸ r,iff_of_false (fun h =>
    k ⟨_,a,choice_lift r ((test t).mpr h)⟩) k⟩

def pushLamp (i : I) (p : Prop) (s : I → Prop) : I → Prop :=
  fun j => if j = i then p else s j

def profiles (e : Edges X) (l : X → Letter J) : List I → X → (I → Prop) → Prop
  | [],_,s => s = fun _ => False
  | i::o,x,s => ∃ y, e true x y ∧ ∃ t, profiles e l o y t ∧ pushLamp i (flash e l x) t = s

theorem profile_some (m : FullEdges e) (l : X → Letter J) (o : List I) (x : X) :
    ∃ s, profiles e l o x s := by
  induction o generalizing x with
  | nil => exact ⟨_,rfl⟩
  | cons i o ih =>
    obtain ⟨y,r⟩ := m x true
    obtain ⟨s,h⟩ := ih y
    exact ⟨_,y,r,s,h,rfl⟩

theorem profile_real (m : FullEdges e) {o : List I} {s : I → Prop}
    (h : profiles e l o x s) :
    ∃ t, Resolution e x t ∧ ∀ i ∈ o, W (probe i o (l ∘ t)) ↔ s i := by
  induction o generalizing x s with
  | nil =>
    obtain ⟨t,r⟩ := pick_tree m x
    exact ⟨_,r,by simp⟩
  | cons j o ih =>
    obtain ⟨y,r,u,v,rfl⟩ := h
    obtain ⟨t,a,b⟩ := ih v
    obtain ⟨k,g,f,w⟩ := flash_real m l x
    refine ⟨_,res_join g (by rwa [a.1]) f (a.1.symm ▸ a),fun i hi => ?_⟩
    have eq (d : Bool) : subtree (l ∘ joinAt x k t) [d] = l ∘ (if d then t else k) :=
      congrArg (l ∘ ·) (join_children x k t d)
    by_cases same : i = j
    · simpa only [probe,same,ite_true,eq,Bool.false_eq_true,ite_false,pushLamp] using w
    · simp only [probe,same,ite_false,eq,ite_true,pushLamp]
      exact b i ((List.mem_cons.mp hi).resolve_left same)

abbrev Question (I : Type) := (I → Prop) → Prop
abbrev LampState (o : List I) := Option (Fin (o.length+1) × Question I)

def lampMode (b : Bool) (o : List I) : Mode J (LampState o) := fun a =>
  match a.2.1 with
  | none => true
  | some _ => b

def lampTest (J : Band) (o : List I) : Machine J (LampState o) where
  delta q a P := match q with
    | none => chooseAt a.1 fun d => P (d,none,a.2)
    | some (k,R) =>
      match (o.drop k.val).head? with
      | none => R (fun _ => False)
      | some i =>
        ∃ p : Prop, (p → P (false,none,base J)) ∧
          P (true,some (⟨min (k.val+1) o.length,by omega⟩,fun t => R (pushLamp i p t)),base J)
  mono q a _ _ h := by
    rcases q with _|⟨k,R⟩
    · exact choice_mono (fun _ => h _)
    · dsimp only
      split
      · exact id
      · exact fun ⟨p,g,v⟩ => ⟨p,fun r => h _ (g r),h _ v⟩

theorem lamp_direct (b : Bool) (o : List I) (e : Edges X) (l : X → Letter J) (x : X) :
    Win (mixed e l (lampTest J o) (lampMode b o)) true (x,none) ↔
      Win (choiceGame true e l (Index.direct J)) true (x,()) :=
  embed (choice_bound _ _ _ _) (fun z => (z.1,none))
    (by rintro ⟨_,⟨⟩⟩ ⟨_,⟨⟩⟩; simp) (fun _ _ => Iff.rfl) (x,())

def rising (R : Question I) := ∀ s t, (∀ i, s i → t i) → R s → R t

theorem lamp_exact (b : Bool) (o : List I) (e : Edges X) (l : X → Letter J)
    (x : X) (k : Fin (o.length+1)) (R : Question I) (h : rising R) :
    Win (mixed e l (lampTest J o) (lampMode b o)) true (x,some (k,R)) ↔
      gather b (profiles e l (o.drop k.val) x) R := by
  generalize w : o.drop k.val = u
  induction u generalizing k x R with
  | nil =>
    rw [one_step (mixed_bound _ _ _ _)]
    simp only [mixed,lampTest,w,List.head?_nil,gather,profiles]
    cases b <;> simp
  | cons i u ih =>
    have le := congrArg List.length w
    simp only [List.length_drop,List.length_cons] at le
    let j : Fin (o.length+1) := ⟨min (k.val+1) o.length,by omega⟩
    have next : o.drop j.val = u := by
      have g : j.val = k.val+1 := by dsimp [j]; omega
      rw [g,← List.drop_drop,w]; rfl
    have grow (p : Prop) : rising (fun s => R (pushLamp i p s)) := by
      intro s t m
      apply h
      intro a
      unfold pushLamp
      split
      · exact id
      · exact m _
    rw [one_step (mixed_bound _ _ _ _)]
    simp only [mixed,lampTest,w,List.head?_cons]
    change (∃ p : Prop, (p → ∃ y, e false x y ∧
      Win (mixed e l (lampTest J o) (lampMode b o)) true (y,none)) ∧
      realize b e true x (fun y => Win (mixed e l (lampTest J o) (lampMode b o)) true
        (y,some (j,fun s => R (pushLamp i p s))))) ↔ _ 

    have larger {p : Prop} (r : p → flash e l x) (s : I → Prop) :
        R (pushLamp i p s) → R (pushLamp i (flash e l x) s) := by
      apply h
      intro a
      unfold pushLamp
      split
      · exact r
      · exact id
    have step (p : Prop) (y : X) := ih y j _ (grow p) next
    simp only [lamp_direct,realize,step]

    cases b
    · simp only [gather,profiles,Bool.false_eq_true,ite_false,forall_exists_index,and_imp]
      constructor
      · rintro ⟨p,r,t⟩ _ y a s d rfl
        exact larger r _ (t _ a _ d)
      · intro v
        exact ⟨_,id,fun y a s d => v _ y a s d rfl⟩
    · simp only [gather,profiles,ite_true]
      constructor
      · rintro ⟨p,r,y,a,s,d,t⟩
        exact ⟨_,⟨y,a,s,d,rfl⟩,larger r _ t⟩
      · rintro ⟨_,⟨y,a,s,d,rfl⟩,v⟩
        exact ⟨_,id,y,a,s,d,v⟩

end SerialProof
end Index
