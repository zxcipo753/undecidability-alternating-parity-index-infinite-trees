module
public import Index.EffectiveDecoder
public import Index.Promise
@[expose] public section
namespace Index
namespace Compile
variable {A B I : Type}

-- Every continuation used in the description of a word family can be
-- run against an actual finite reader. The state set is listed explicitly.
structure DFA (A : Type) where
  State : Type
  listing : Listing State
  start : State
  next : State → A → State
  final : State → Bool

def DFA.reader (D : DFA A) : Reader A D.State :=
  ⟨D.start,D.next,fun s => D.final s = true⟩
def Hits (D : DFA A) (x : List A) := Reads D.reader x

def emptyDFA (A : Type) : DFA A := ⟨_,listUnit,(),fun _ _ => (),fun _ => false⟩

def either (C D : DFA A) : DFA A :=
  ⟨_,listPair C.listing D.listing,(C.start,D.start),
   fun z a => (C.next z.1 a,D.next z.2 a),fun z => C.final z.1 || D.final z.2⟩

theorem either_hits (C D : DFA A) (x : List A) :
    Hits (either C D) x ↔ Hits C x ∨ Hits D x := by
  have aux : ∀ z, x.foldl (either C D).next z =
      (x.foldl C.next z.1,x.foldl D.next z.2) := by
    induction x with
    | nil => exact fun _ => rfl
    | cons a x ih => exact fun z => ih _
  simp only [Hits,Reads,DFA.reader,aux]
  exact Bool.or_eq_true_iff

def alternatives (f : I → DFA A) : List I → DFA A
  | [] => emptyDFA A
  | i::l => either (f i) (alternatives f l)

theorem alternatives_hits (f : I → DFA A) (l : List I) (x : List A) :
    Hits (alternatives f l) x ↔ ∃ i ∈ l, Hits (f i) x := by
  induction l with
  | nil => simp [alternatives,Hits,Reads,DFA.reader,emptyDFA]
  | cons i l ih => simp [alternatives,either_hits,ih]

def concatenate (C D : DFA A) : DFA A := by
  letI := D.listing.eq
  letI := enumerated D.listing
  exact ⟨_,listPair C.listing (listBits D.listing),
    (C.start,fun y => C.final C.start && decide (D.start = y)),
    fun z a => (C.next z.1 a,fun y => (C.final (C.next z.1 a) && decide (D.start = y)) ||
      decide (∃ s, z.2 s = true ∧ D.next s a = y)),
    fun z => decide (∃ y, z.2 y = true ∧ D.final y = true)⟩

theorem concat_hits (C D : DFA A) (w : List A) :
    Hits (concatenate C D) w ↔ Cat (Hits C) (Hits D) w := by
  let T := concatenate C D
  have aux : ∀ x, (x.foldl T.next T.start).1 = x.foldl C.next C.start ∧
      ∀ y, (x.foldl T.next T.start).2 y = true ↔ splitAtWord (Hits C) D.reader x y := by
    intro x
    induction x using List.reverseRecOn with
    | nil =>
      refine ⟨rfl,fun y => ?_⟩
      simp [T,concatenate,splitAtWord,Hits,Reads,DFA.reader]
    | append_singleton x a ih =>
      rw [List.foldl_append,List.foldl_append]
      simp only [List.foldl_cons,List.foldl_nil]
      refine ⟨congrArg (fun q => C.next q a) ih.1,fun y => ?_⟩
      rw [split_snoc]
      let _ := D.listing.eq
      let _ := enumerated D.listing
      change ((C.final (C.next (x.foldl T.next T.start).1 a) && decide (D.start = y)) ||
        decide (∃ s, (x.foldl T.next T.start).2 s = true ∧ D.next s a = y)) = true ↔ _
      simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ih.1,ih.2]
      simp only [Hits,Reads,DFA.reader,List.foldl_append,List.foldl_cons,List.foldl_nil]
  let _ := D.listing.eq
  let _ := enumerated D.listing
  change decide (∃ y, (w.foldl T.next T.start).2 y = true ∧ D.final y = true) = true ↔ _
  simp only [decide_eq_true_eq,(aux w).2]
  exact ⟨fun ⟨_,⟨x,y,e,a,rfl⟩,b⟩ => ⟨x,y,e,a,b⟩,
    fun ⟨x,y,e,a,b⟩ => ⟨_,⟨x,y,e,a,rfl⟩,b⟩⟩

structure Plan (F : Generator A) where
  run : ∀ (B : Type) [DecidableEq B], (A → B) → DFA B
  correct : ∀ (B : Type) [DecidableEq B] (f : A → B) (P : List B → Prop),
    F (fun x => P (x.map f)) ↔ ∃ x, Hits (run B f) x ∧ P x

variable {F H : Generator A}

def plan_eq (r : Plan F) (e : ∀ P, F P ↔ H P) : Plan H :=
  ⟨r.run,fun B _ f P => (e _).symm.trans (r.correct B f P)⟩

def plan_map (r : Plan F) (f : A → B) : Plan (fun P => F (fun x => P (x.map f))) :=
  ⟨fun X _ g => r.run X (g ∘ f),fun X _ g P => by
    simp only [List.map_map]; exact r.correct X (g ∘ f) P⟩

def plan_cat (l : Plan F) (r : Plan H) :
    Plan (fun P => F (fun x => H (fun y => P (x ++ y)))) := by
  refine ⟨fun B _ f => concatenate (l.run B f) (r.run B f),fun B _ f P => ?_⟩
  have nn := fun x => r.correct B f (fun y => P (x ++ y))
  simp only [List.map_append,nn,concat_hits]
  rw [l.correct B f (fun x => ∃ y, Hits (r.run B f) y ∧ P (x ++ y))]
  exact ⟨fun ⟨x,a,y,b,c⟩ => ⟨_,⟨x,y,rfl,a,b⟩,c⟩,
    fun ⟨_,⟨x,y,rfl,a,b⟩,c⟩ => ⟨x,a,y,b,c⟩⟩

class Listable (I : Type) where
  enum : Listing I
instance : Listable Unit := ⟨listUnit⟩
instance : Listable Bool := ⟨listBool⟩
instance [Listable A] : Listable (Option A) := ⟨listOption Listable.enum⟩
instance [Listable A] [Listable B] : Listable (A × B) := ⟨listPair Listable.enum Listable.enum⟩
instance [Listable A] [Listable B] : Listable (A ⊕ B) := ⟨listSum Listable.enum Listable.enum⟩
instance (n : ℕ) : Listable (Fin n) := ⟨listFin n⟩

def listing (A : Type) [Listable A] : Listing A := Listable.enum

def plan_union [Listable I] {L : I → Generator A} (h : ∀ i, Plan (L i)) :
    Plan (fun P => ∃ i, L i P) := by
  refine ⟨fun B _ f => alternatives (fun i => (h i).run B f) (listing I).states,
    fun B _ f P => ?_⟩
  simp only [(h _).correct,alternatives_hits,(listing I).all,true_and]
  exact ⟨fun ⟨i,x,a,b⟩ => ⟨x,⟨i,a⟩,b⟩,fun ⟨x,⟨i,a⟩,b⟩ => ⟨i,x,a,b⟩⟩

def plan_or (l : Plan F) (r : Plan H) : Plan (fun P => F P ∨ H P) := by
  refine ⟨fun B _ f => either (l.run B f) (r.run B f),fun B _ f P => ?_⟩
  simp only [l.correct,r.correct,either_hits]
  exact ⟨fun h => h.elim (fun ⟨x,a,b⟩ => ⟨x,.inl a,b⟩) (fun ⟨x,a,b⟩ => ⟨x,.inr a,b⟩),
    fun ⟨x,a,b⟩ => a.elim (fun z => .inl ⟨x,z,b⟩) (fun z => .inr ⟨x,z,b⟩)⟩

def plan_when (p : Prop) [Decidable p] (r : Plan F) : Plan (fun P => p ∧ F P) :=
  if e : p then plan_eq r (by intro P; simp [e])
  else ⟨fun B _ _ => emptyDFA B,by intros; simp [e,Hits,Reads,DFA.reader,emptyDFA]⟩

def plan_nil (A : Type) : Plan (fun P : List A → Prop => P []) := by
  refine ⟨fun _ _ _ => ⟨_,listBool,true,fun _ _ => false,id⟩,fun B _ f P => ?_⟩
  have no : ∀ x : List B, x.foldl (fun _ _ => false) false = false := by
    intro x; induction x with
    | nil => rfl
    | cons _ _ ih => exact ih
  have h : ∀ x : List B, x.foldl (fun _ _ => false) true = true ↔ x = [] := by
    rintro (_|⟨a,x⟩) <;> simp [no]
  simp [Hits,Reads,DFA.reader,h]

def plan_one (a : A) : Plan (fun P => P [a]) := by
  refine ⟨fun _ _ f => ⟨_,listOption listBool,none,
    fun s b => some (decide (s = none ∧ b = f a)),fun s => decide (s = some true)⟩,
    fun B _ f P => ?_⟩
  let step := fun s (b : B) => some (decide (s = (none : Option Bool) ∧ b = f a))
  have no : ∀ w b, List.foldl step (some b) w = some true ↔ b = true ∧ w = [] := by
    intro w
    induction w with
    | nil => simp
    | cons x w ih =>
      intro b
      rw [List.foldl_cons,show step (some b) x = some false by simp [step],ih]
      simp
  have h : ∀ x, List.foldl step none x = some true ↔ x = [f a] := by
    rintro (_|⟨b,x⟩)
    · simp
    · rw [List.foldl_cons,no]; simp
  change P ([a].map f) ↔ ∃ x, decide (x.foldl step none = some true) = true ∧ P x
  simp [h]

def plan_fixed (x : List A) : Plan (fun P => P x) := by
  induction x with
  | nil => exact plan_nil _
  | cons a x ih => exact plan_cat (plan_one a) ih

def plan_many [Listable A] (f : A → B) : Plan (fun P => ∃ x : List A, P (x.map f)) := by
  letI := (listing A).eq
  letI := enumerated (listing A)
  refine ⟨fun C _ g => ⟨_,listBool,true,fun p c => p && decide (∃ a, g (f a) = c),id⟩,
    fun C _ g P => ?_⟩
  let L := fun w : List C => ∀ c ∈ w, ∃ a, g (f a) = c
  let step := fun p c => p && decide (∃ a, g (f a) = c)
  have e : ∀ w p, List.foldl step p w = true ↔ p = true ∧ L w := by
    intro w
    induction w with
    | nil => simp [L]
    | cons x w ih =>
      intro p
      rw [List.foldl_cons,ih]
      simp [step,L,and_assoc]
  change (∃ x : List A, P ((x.map f).map g)) ↔ ∃ x, x.foldl step true = true ∧ P x
  simp only [e,true_and]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨_,?_,h⟩
    intro c m
    obtain ⟨b,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp r
    exact ⟨a,rfl⟩
  · rintro ⟨w,h,p⟩
    suffices ∃ x, (List.map f x).map g = w by
      obtain ⟨x,rfl⟩ := this
      exact ⟨x,p⟩
    clear p
    induction w with
    | nil => exact ⟨[],rfl⟩
    | cons c w ih =>
      obtain ⟨a,rfl⟩ := h c List.mem_cons_self
      obtain ⟨x,rfl⟩ := ih (fun d m => h d (List.mem_cons_of_mem _ m))
      exact ⟨a::x,rfl⟩

end Compile
end Index
