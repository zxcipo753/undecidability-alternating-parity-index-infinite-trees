module
public import Index.OrderedSpines
@[expose] public section
namespace Index
namespace Compile
variable {J K : Band} {A I G Q : Type} {L : Tree A → Prop}

def recolor (x : FixedTable J L) (f : Color J → Color K)
    (eq : ∀ t, Accept (widen x.test f) x.start t ↔ Accept x.test x.start t) :
    FixedTable K L :=
  ⟨_,x.states,widen x.test f,⟨fun r a w => x.table.read r a (fun z => w (z.1,z.2.1,f z.2.2)),
    fun _ _ _ => x.table.spec _ _ _⟩,x.start,fun t => (eq t).trans (x.spec t)⟩

def changeColor (x : FixedTable J L) (f : Color J → Color K)
    (eq : ∀ c, color K (f c) = color J c) : FixedTable K L :=
  recolor x f (fun t => by unfold Accept; rw [widen_run _ _ eq])

def raiseTable (x : FixedTable J L) : FixedTable (larger J) L :=
  changeColor x (keep J) (fun _ => rfl)

def negate (x : FixedTable J L) : FixedTable (up J) (fun t => ¬ L t) :=
  ⟨_,x.states,dualTest x.test,negativeTable x.table,x.start,fun t =>
    (negative_exact _ _ _).trans (not_congr (x.spec t))⟩

def raiseNot (x : FixedTable J L) : FixedTable (larger J) (fun t => ¬ L t) :=
  changeColor (negate x) (bump J) (by intro c; simp [bump,color,up,larger]; omega)

def rootCheck (J : Band) (p : A → Prop) [DecidablePred p] :
    FixedTable J (fun t => p (t [])) :=
  ⟨_,listUnit,letter_test J p,⟨fun _ a _ => decide (p a),fun _ _ _ => decide_eq_true_iff⟩,
    (),fun _ => one_step (run_bound _ _) _⟩

def allOf {P : I → Tree A → Prop} (d : ∀ i, FixedTable J (P i)) :
    (l : List I) → FixedTable J (fun t => ∀ i ∈ l, P i t)
  | [] => fixedChange (rootCheck J (fun _ : A => True)) (by simp)
  | i::l => fixedChange (fixedAnd (d i) (allOf d l)) (by simp)

def shapeCode (K J : Band) : (l : List I) → FixedTable K (Shape J l)
  | [] => by
    refine ⟨_,listUnit,everywhere K (· = pad J),⟨fun _ a w => decide (a = pad J) &&
      (w (false,(),sink K true) && w (true,(),sink K true)),?_⟩,(),fun t => ?_⟩
    · intro r a w; simp [everywhere]
    · exact (all_exact _ _ _).trans ⟨fun h => funext h,fun h u => congrFun h u⟩
  | _::l => fixedAnd (rootCheck K (· = pad J)) (fixedNext (shapeCode K J l) true)

variable [Listable G]

def ExactSide (J : Band) (z : Sym G) (t : Board J) :=
  ∃ g, (∀ i, W (g i) ↔ orderSym i z) ∧ t = hub (pad J) g (places (Sym G))

def exactSideCode (J : Band) (z : Sym G) : FixedTable (larger J) (ExactSide J z) := by
  letI := (listing G).eq
  letI := enumerated (listing G)
  let l := places (Sym G)
  let L := fun i (t : Board J) => W (probe i l t) ↔ orderSym i z
  let each : ∀ i, FixedTable (larger J) (L i) := fun i =>
    if h : i = z ∨ ∃ a b, z = Sum.inr (a,b) ∧ (i = Sum.inl (false,a) ∨ i = Sum.inl (true,b))
    then fixedChange (raiseTable (fixedProbe J i l)) (by
      change orderSym i z at h; intro t; simp [L,h])
    else fixedChange (raiseNot (fixedProbe J i l)) (by
      change ¬ orderSym i z at h; intro t; simp [L,h])
  refine fixedChange (fixedAnd (shapeCode _ J l) (allOf each l)) ?_
  intro t
  constructor
  · rintro ⟨h,e⟩
    exact ⟨fun i => probe i l t,fun i => e i (mem_places _),
      (rebuild_hub l clean_places t h _ (fun _ _ => rfl)).symm⟩
  · rintro ⟨g,e,rfl⟩
    refine ⟨shape_hub _ _,?_⟩
    intro i m
    unfold L
    rw [probe_hub _ _ _ _ m]
    exact e i

variable {S : Sym G → Type}
  (B : Reader (Sym G) Q) (C : ∀ z, Test K (Letter J) (S z)) (q : ∀ z, S z)
  (ok : ∀ z t, Accept (C z) (q z) t ↔ ExactSide J z t)

include ok in
theorem spine_query (z : Sym G) (t : Board J) :
    Accept (spineTest B C q) (.inr ⟨z,q z⟩) t ↔ ExactSide J z t := by
  let f : Pos (S z) → Pos (Option Q ⊕ Sigma S) := fun x => (x.1,.inr ⟨z,x.2⟩)
  have inj : Function.Injective f := by rintro ⟨x,v⟩ ⟨y,w⟩; simp [f]
  exact (embed (H := run (spineTest B C q) t) (run_bound (C z) t)
    f inj (fun _ _ => Iff.rfl) ([],q z)).trans (ok z t)

include ok in
theorem spine_exact (p : Q) (t : Board J) :
    Accept (spineTest B C q) (.inl (some p)) t ↔
      ∃ z, Spine J z t ∧ B.final (z.foldl B.next p) := by
  let T := spineTest B C q
  constructor
  · rintro ⟨R,h⟩
    by_contra n
    let D := fun (x : Pos Q) => R.dom (x.1,.inl (some x.2)) ∧
      ¬ ∃ z, Spine J z (subtree t x.1) ∧ B.final (z.foldl B.next x.2)
    let E := fun (x : Subtype D) k (y : Subtype D) => k = color K (sink K false) ∧
      R.edge (x.val.1,.inl (some x.val.2)) k (y.val.1,.inl (some y.val.2))
    have step : ∀ x, ∃ k y, E x k y := by
      rintro ⟨⟨u,r⟩,m,bad⟩
      change ¬ ∃ z, Spine J z (subtree t u) ∧ B.final (z.foldl B.next r) at bad
      have l : (run T t).step (u,.inl (some r)) (R.edge (u,.inl (some r))) := R.play _ m
      rcases l with ⟨yes,e,f⟩|⟨head,a,b,c⟩
      · have w : Win (run T t) true (u,.inl none) := by
          apply (one_step (run_bound T t) _).mpr
          exact ⟨e,fun i => ⟨R,R.stay _ _ _ (f i)⟩⟩
        have eq := (stop_exact B C q _).mp ((subtree_exact T t u _).mp w)
        rw [eq] at bad
        exact False.elim (bad ⟨[],.stop,yes⟩)
      · obtain ⟨g,k,side⟩ := (spine_query B C q ok a _).mp ((subtree_exact T t (true::u) _).mp
          ⟨R,R.stay _ _ _ b⟩)
        refine ⟨_,⟨(false::u,B.next r a),R.stay _ _ _ c,?_⟩,rfl,c⟩
        rintro ⟨x,w,v⟩
        have eq : subtree t u = joinAt (pad J) (subtree t (false::u))
            (hub (pad J) g (places (Sym G))) := by
          have z := (join_rebuild (subtree t u)).symm
          rw [descend_twice,descend_twice] at z
          change subtree t u = joinAt (t u) (subtree t (false::u)) (subtree t (true::u)) at z
          rw [head,side] at z
          exact z
        rw [eq] at bad
        exact bad ⟨a::x,.cons g k w,v⟩
    have init : D ([],p) := by
      refine ⟨h,?_⟩
      change ¬ ∃ z, Spine J z (subtree t []) ∧ B.final (z.foldl B.next p)
      rwa [show subtree t [] = t by funext w; simp [subtree]]
    obtain ⟨u,c,_,path⟩ := chain E ⟨_,init⟩ step
    exact Bool.false_ne_true (good_unique (constant_good false (fun j => (path j).1))
      (R.parity (fun j => ((u j).val.1,.inl (some (u j).val.2))) c (fun j => (path j).2)))
  · rintro ⟨z,r,s⟩
    induction r generalizing p with
    | stop =>
      rw [fork_exact]
      exact Or.inl ⟨s,rfl,fun _ => (stop_exact B C q _).mpr rfl⟩
    | @cons a x t g b _ ih =>
      rw [join_exact]
      exact Or.inr ⟨rfl,a,(spine_query B C q ok _ _).mpr ⟨g,b,rfl⟩,ih _ s⟩

def spineTable (D : DFA (Sym G)) {T : ∀ i, Test K (Letter J) (S i)}
    (u : ∀ i, BoolTable (T i)) (p : ∀ i, S i) : BoolTable (spineTest D.reader T p) := by
  letI := enumerated (listing (Sym G))
  refine ⟨fun r a w => match r with
    | .inl none => decide (a = (false,base J) ∧ ∀ i, w (i,.inl none,sink K true) = true)
    | .inl (some s) => decide
        ((D.final s = true ∧ a = (false,base J) ∧ ∀ i, w (i,.inl none,sink K true) = true) ∨
         (a = pad J ∧ ∃ z, w (true,.inr ⟨z,p z⟩,base K) = true ∧
           w (false,.inl (some (D.next s z)),sink K false) = true))
    | .inr y => (u y.1).read y.2 a (fun z => w (z.1,.inr ⟨y.1,z.2.1⟩,z.2.2)),?_⟩
  rintro ((_ | s) | y) a w
  · exact decide_eq_true_iff
  · exact decide_eq_true_iff
  · exact (u y.1).spec _ _ _

def wordCode (J : Band) {R : List (Sym G) → Prop} (r : Plan (fun P => ∃ x, R x ∧ P x)) :
    FixedTable (larger J) (wordTree J R) := by
  let D := readerFor r
  let d := fun z : Sym G => exactSideCode J z
  let U := fun z => (d z).test
  let p := fun z => (d z).start
  refine ⟨_,listSum (listOption D.listing) (listDependent (listing _) (fun z => (d z).states)),
    spineTest D.reader U p,spineTable D (fun z => (d z).table) p,.inl (some D.start),fun t => ?_⟩
  rw [spine_exact D.reader U p (fun z => (d z).spec)]
  exact ⟨fun ⟨z,h,e⟩ => ⟨z,(reader_for r z).mp e,h⟩,
    fun ⟨z,e,h⟩ => ⟨z,h,(reader_for r z).mpr e⟩⟩

end Compile
end Index
