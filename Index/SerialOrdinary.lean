module
public import Index.ReverseBand
public import Index.SerialOrder
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open Mark
variable {L : Bool → Band} {S : Bool → Type} {D : Type}

def direct (T : SideTests X A D) (s : SignalsAt X A D) : Flags where
  C := readPair T s
  H i := readBase T s ∧ readPair T s ∧ differentAt T s (!i)
  R i := readBase T s ∧ (¬ readPair T s ∨ differentAt T s (!i))

theorem direct_table (T : SideTests X A D) (s : SignalsAt X A D)
    (dis : ∀ l : X → A, (∀ y, s y (.inl (l y))) → readPair T s →
      ¬ differentAt T s false → ¬ differentAt T s true → False)
    (f : Mark) (e : graphDecode T s = .letter f) : Table f (direct T s) := by
  by_cases n : exclusiveBits s
  swap
  · simp [graphDecode,n] at e
  by_cases d : readBase T s
  · by_cases c : readPair T s
    · by_cases y : differentAt T s true
      · by_cases z : differentAt T s false
        · simp [graphDecode,n,d,c,y,z] at e
        · simp [graphDecode,n,d,c,y,z] at e
          subst f
          simp [Table,direct,d,c,y,z]
      · have z : differentAt T s false := by
          obtain ⟨x,h,_⟩ := d
          exact Classical.byContradiction (fun k => dis x h c k y)
        simp [graphDecode,n,d,c,y] at e
        subst f
        simp [Table,direct,d,c,y,z]
    · simp [graphDecode,n,d,c] at e
      subst f
      simp [Table,direct,d,c]
  · by_cases c : readPair T s
    · simp [graphDecode,n,d,c] at e
      subst f
      simp [Table,direct,d,c]
    · simp [graphDecode,n,d,c] at e

variable (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (L i) (S i))

def Apart :=
  ∀ (X : Type) (e : Edges X), FullEdges e → ∀ x (l : X → A),
    Win (mixed e l (B false) (b false)) true (x,q false) →
      ¬ Win (mixed e l (B true) (b true)) true (x,q true)

theorem ordinary_queries [Fintype A] [Fintype Q] [∀ i, Fintype (S i)]
    (width : 3 ≤ J.width) (o : List (Bit A (Tape A L S))) (h : Apart B q b) :
    ∃ H : Feed J J Bool, (∀ i, (H i).ranked Empty.elim) ∧
      ∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
        Consistent (reading U r a B q o M x) ((sampleAt M H).label x) := by
  let Z := Letter (up J)
  obtain ⟨c,nc,ec⟩ := collision_query Z J o
  obtain ⟨d,nd,ed⟩ := base_query Z o U r a
  obtain ⟨t,nt,et⟩ := pair_query Z o B q width
  obtain ⟨p,np,ep⟩ := pair_query Z o B q (J := up J) width
  choose w nw ew using fun i => difference_query Z J o Prod.fst i
  let y := fun i => Mu.disj (invert p) (w (!i))
  refine ⟨circuit c d t w y,?_,fun X M m x => ?_⟩
  · rintro ((_ | _) | (_ | ⟨(_ | _),i⟩))
    · exact ⟨nc.1,nd.1,nt.1⟩
    · exact ⟨nc.1,nd.1,nt.1,(nw _).1,(nw _).1⟩
    · exact nt.1
    · exact ⟨nd.1,nt.1,(nw _).1⟩
    · exact ⟨nd.1,invert_rank _ _ np.1,(nw _).1⟩
  let s := lit o M x
  let D := sides U r a B q M.edge x
  have ex := graph_exceptions D s
  have cl : interp M c Empty.elim x ↔ ¬ exclusiveBits s := ec X M x
  by_cases k : exclusiveBits s
  · have db : interp M d Empty.elim x ↔ readBase D s := ed X M x m k
    have tb : interp M t Empty.elim x ↔ readPair D s := et X M x m k
    have wb : ∀ i, interp M (w i) Empty.elim x ↔ differentAt D s i :=
      fun i => ew i X M x m k
    have pb : interp M (invert p) Empty.elim x ↔ ¬ readPair D s :=
      (invert_closed M p x).trans (not_congr (ep X M x m k))
    refine ⟨(or_congr cl (or_congr db tb)).trans ex.1.symm,
      (or_congr cl (and_congr db (and_congr tb (and_congr (wb false) (wb true))))).trans ex.2.symm,?_⟩
    have eq : flagsOf ((sampleAt M (circuit c d t w y)).label x) = direct D s := by
      have he : ∀ i, (interp M d Empty.elim x ∧ interp M t Empty.elim x ∧
          interp M (w (!i)) Empty.elim x) ↔ (direct D s).H i :=
        fun i => and_congr db (and_congr tb (wb _))
      have re : ∀ i, (interp M d Empty.elim x ∧ interp M (y i) Empty.elim x) ↔
          (direct D s).R i := fun i => and_congr db (or_congr pb (wb _))
      exact congr (congr (congrArg Flags.mk (propext tb)) (funext fun i => propext (he i)))
        (funext fun i => propext (re i))
    rw [eq]
    apply direct_table
    intro l full cert f g
    have sound := side_sound U r a B q b m x
    exact h _ _ (reachable_serial m x) _ l
      (projected D sound full cert f) (projected D sound full cert g)
  · have top : reading U r a B q o M x = .top := ex.2.mpr (Or.inl k)
    rw [top]
    exact ⟨iff_of_true (Or.inl (cl.mpr k)) (by decide),iff_of_true (Or.inl (cl.mpr k)) rfl,
      fun f e => by contradiction⟩

theorem serial_ordinary [Fintype A] [Fintype Q] [∀ i, Fintype (S i)]
    (width : 3 ≤ J.width) (o : List (Bit A (Tape A L S))) (h : Apart B q b) :
    ∃ p : Probe J (Letter (up J)), p.ranked Empty.elim ∧
      ∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
        interp M p Empty.elim x ↔ onGraph U r a B q o M x := by
  obtain ⟨H,n,f⟩ := ordinary_queries U r a B q b width o h
  obtain ⟨p,k,w⟩ := circuit_formula width
  exact ⟨insertQueries H p,(insert_ready H (R := Eq) (fun i => ⟨n i,positive_eq _⟩)
    p Empty.elim k.1).1,fun X M m => w X M m H _ (f X M m)⟩

end SerialProof
end Index
