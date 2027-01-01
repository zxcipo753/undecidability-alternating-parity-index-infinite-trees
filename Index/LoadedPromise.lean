module
public import Index.LoadedSource
@[expose] public section
namespace Index
namespace Effective
open Compile
variable {J : Band} {Q G : Type} [Listable Q] [Listable G]

def SeedPos (J : Band) (start : Config Q G) (bound : ℕ) :=
  Compile.wordTree J (Tagged (Beginnings start bound))

theorem seed_mode (J : Band) (M : MachineRule Q G)
    (start : Config Q G) (bound : ℕ) (b : Bool) :
    ∃ L, Recognizes J L ∧ (∀ t, SeedPos J start bound t → (L t ↔ false = b)) ∧
      (∀ t, Compile.Negatives J M t → (L t ↔ true = b)) := by
  let _ := enumerated (listing Q)
  let _ := enumerated (listing G)
  let B := firstMode Q G b
  refine ⟨_,Compile.above_test B J,?_,?_⟩
  · rintro _ ⟨_,⟨i,_,⟨l,x,y,_,_,rfl⟩,rfl⟩,p⟩
    simp only [Compile.above_exact B p,below_tag,exists_eq_left]
    exact mode_exact _ _ _
  · rintro _ ⟨_,⟨i,_,⟨c,l,j,x,k,y,u,v,_,_,rfl⟩,rfl⟩,p⟩
    simp only [Compile.above_exact B p,below_tag,exists_eq_left]
    exact mode_exact _ _ _

theorem seed_valid (J : Band) (M : MachineRule Q G)
    (start : Config Q G) (bound : ℕ) :
    (∀ t, SeedPos J start bound t ∨ Compile.Negatives J M t → Compile.Domain J M t) ∧
    (∀ t, SeedPos J start bound t → ¬ Compile.Negatives J M t) ∧
    (∃ L, Recognizes J L ∧ Separates (SeedPos J start bound) (Compile.Negatives J M) L) ∧
    (∃ L, Recognizes J L ∧ Separates (Compile.Negatives J M) (SeedPos J start bound) L) := by
  obtain ⟨L,h,s,t⟩ := seed_mode J M start bound false
  obtain ⟨K,g,u,v⟩ := seed_mode J M start bound true
  have a : Separates (SeedPos J start bound) (Compile.Negatives J M) L :=
    ⟨fun x p => (s x p).mpr rfl,fun x n r => Bool.false_ne_true ((t x n).mp r).symm⟩
  refine ⟨?_,fun x p n => a.2 x n (a.1 x p),⟨L,h,a⟩,K,g,fun x n => (v x n).mpr rfl,
    fun x p r => Bool.false_ne_true ((u x p).mp r)⟩
  rintro _ (⟨z,⟨i,x,p,rfl⟩,d⟩|⟨z,⟨i,x,p,rfl⟩,d⟩)
  · exact ⟨_,Or.inl ⟨i,x,begins_valid start bound _ p,rfl⟩,d⟩
  · exact ⟨_,Or.inl ⟨i,x,error_vertex _ p,rfl⟩,d⟩

theorem seed_bits (J : Band) (M : MachineRule Q G)
    (start : Config Q G) (bound : ℕ) (zero : start.head = 0) (h : Stops M start) :
    ∃ L : Bool → Board J → Prop, (∀ i, Recognizes J (L i)) ∧
    (∀ t, Compile.enlargedLeaf J M t → ∃ i, L i t) ∧
    ∀ t, Compile.Domain J M t → ∃ i, (SeedPos J start bound t → i = true) ∧ (Compile.Negatives J M t → i = false) ∧
      ∀ j, L j t ↔ j = i := by
  let _ := enumerated (listing Q)
  let _ := enumerated (listing G)
  obtain ⟨Y,fin,B,inv⟩ := (loaded_iff M start zero bound).mp h
  let L := fun i : Bool => if i then Compile.Above (J := J) (Reads B) else Compile.Above (Reads (flipReader B))
  refine ⟨L,?_,?_,partition_leaf ?_ ?_ ?_⟩
  · intro i
    cases i
    · exact Compile.above_test _ _
    · exact Compile.above_test _ _
  · rintro t ⟨k,x,r,_⟩
    by_cases m : Reads B x
    · exact ⟨true,k,x,r,m⟩
    · exact ⟨false,k,x,r,m⟩
  · rintro _ ⟨_,⟨i,x,r,rfl⟩,p⟩
    exact (Compile.above_exact B p).mpr ⟨x,(below_tag _ _ _).mpr rfl,inv.1 x r⟩
  · rintro _ ⟨_,⟨i,x,r,rfl⟩,p⟩
    exact (Compile.above_exact (flipReader B) p).mpr ⟨x,(below_tag _ _ _).mpr rfl,inv.2.1 x r⟩
  · rintro _ ⟨z,m,p⟩
    simp only [L,Bool.false_eq_true,ite_false,ite_true]
    rw [Compile.above_exact B p,Compile.above_exact (flipReader B) p]
    change (∃ x, BelowWord x z ∧ Reads B x) ↔ ¬ ∃ x, BelowWord x z ∧ ¬ Reads B x
    rcases m with ⟨i,x,_,rfl⟩|⟨x,y,v,w,d,rfl⟩
    · simp [below_tag]
    · have l := d.elim (congrArg List.length) (edge_length M x y)
      have u := d.elim (fun eq => iff_of_eq (congrArg (Reads B) eq)) (inv.2.2 _ _ v w)
      simp only [fun a => below_edge a x y l]
      constructor
      · rintro ⟨a,rfl|rfl,k⟩ ⟨b,rfl|rfl,j⟩ <;> tauto
      · intro no
        exact ⟨x,Or.inl rfl,Classical.byContradiction (fun r => no ⟨x,Or.inl rfl,r⟩)⟩

theorem seed_partition (J : Band) (M : MachineRule Q G)
    (start : Config Q G) (bound : ℕ) (zero : start.head = 0) :
    Partition J (Compile.Domain J M) (SeedPos J start bound) (Compile.Negatives J M) ↔ Stops M start := by
  let _ := enumerated (listing Q)
  let _ := enumerated (listing G)
  constructor
  · intro p
    exact (loaded_iff M start zero bound).mpr (Compile.extract_invariant (edge_length M) error_vertex p)
  · intro h
    obtain ⟨L,r,_,bits⟩ := seed_bits J M start bound zero h
    have sub := (seed_valid J M start bound).1
    refine ⟨L,r,?_,?_,?_⟩
    · intro t u
      obtain ⟨i,a,_,e⟩ := bits t (sub _ (.inl u))
      exact (e true).mpr (a u).symm
    · intro t u
      obtain ⟨i,_,b,e⟩ := bits t (sub _ (.inr u))
      exact (e false).mpr (b u).symm
    · intro t u
      obtain ⟨i,_,_,e⟩ := bits t u
      rw [e,e]; cases i <;> simp

theorem seed_cover (width : 3 ≤ J.width) (M : MachineRule Q G)
    (start : Config Q G) (bound : ℕ) (zero : start.head = 0) :
    Feasible J (Compile.prescribed J M) (Sign (Compile.Domain J M) (SeedPos J start bound) (Compile.Negatives J M)) ↔ Stops M start := by
  refine ⟨fun f => ?_,fun h => ?_⟩
  · apply (seed_partition J M start bound zero).mp
    apply (signs_partition width (seed_valid J M start bound).1).mp
    obtain ⟨Y,tests,_,z⟩ := f
    exact ⟨_,tests true,fun x m => (z true x m).1,fun x m => (z false x m).2⟩
  obtain ⟨L,r,cov,leaves⟩ := seed_bits J M start bound zero h
  unfold Recognizes at r
  choose X fin B p e using r
  choose Y fy C q z using fun k : Bool × Bool => marked_tests width k.1 k.2
  let F := evalTest B p C q
  have bits : ∀ x : Term J (Compile.Domain J M), ∃ i, Values (SeedPos J start bound) (Compile.Negatives J M) x i ∧
      ∀ j, Accept F (.inl j) (render (tags J) x) ↔ j = i := by
    apply actual_bits B p C q _ z
    intro t v
    obtain ⟨i,s,a,w⟩ := leaves t v
    exact ⟨i,s,a,fun j => (e j t).trans (w j)⟩
  have yes : ∀ t, Compile.enlargedLeaf J M t → ∃ i, Accept (B i) (p i) t := by
    intro t l
    obtain ⟨i,u⟩ := cov t l
    exact ⟨i,(e i _).mpr u⟩
  let P := fun i t => Compile.prescribed J M t ∧ Accept F (.inl i) t
  refine ⟨P,fun i => inter (Compile.prescribed_test width M)
    ⟨_,inferInstance,F,.inl i,fun _ => Iff.rfl⟩,?_,?_⟩
  · intro t
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨i,m⟩ := eval_coverage B p C q yes z x
      exact ⟨i,⟨x,rfl⟩,m⟩
    · exact fun ⟨_,w⟩ => w.1
  · rintro i _ ⟨x,s,rfl⟩
    obtain ⟨j,v,a⟩ := bits x
    have eq := s j v
    subst j
    refine ⟨⟨forms_inclusion (Compile.enlarged_sub J M) x,(a _).mpr rfl⟩,fun u => ?_⟩
    have imp := (a _).mp u.2
    cases i <;> contradiction

end Effective
end Index
