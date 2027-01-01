module
public import Index.ClockPairs
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open SyntaxCode Effective
variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Letter J) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated J) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Board J → Prop}

variable (o : List (Bit (Letter J) (Ledger J L S)))

noncomputable def display (n : ℕ) (M : LampFrame Z X) (x : X) :=
  graphDecode (tracks U r B q n M.edge x) (lit o M x)

variable [Fintype Q] [∀ i, Fintype (S i)] (al : Listing (Letter (up J) × Bool))

theorem numbered_queries (width : 3 ≤ J.width) (h : Witnesses B q V)
    (dis : ∀ n t, V n false t → ¬ V n true t) :
    ∃ H : ℕ → Feed J J Bool, (∀ i, Numbered al (fun n => H n i)) ∧
      (∀ n i, (H n i).ranked Empty.elim) ∧
      ∀ n (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
        Consistent (display U r B q o n M x) ((sampleAt M (H n)).label x) := by
  let Z := Letter (up J)
  obtain ⟨c,nc,ec⟩ := collision_query Z J o
  obtain ⟨d,nd,ed⟩ := base_query Z o U r (fun _ => false)
  obtain ⟨t,ct,nt,et⟩ := rows_query U r B q al o width
  obtain ⟨p,cp,np,ep⟩ := rows_query U r B q al o (K := up J) width
  choose w nw ew using fun i => difference_query Z J o (fun y => y.1.1) i
  let F := fun n => circuit c d (t n) w (fun i => .disj (invert (p n)) (w (!i)))
  have k : ∀ i, Numbered al (fun n => F n i) := by
    have fixed (v : Probe J Z) : Numbered al (fun _ => v) := Computable.const _
    rintro ((_ | _) | (_ | ⟨(_ | _),i⟩))
    · exact num_or (fixed c) (num_or (fixed d) ct)
    · exact num_or (fixed c) (num_and (fixed d) (num_and ct (num_and (fixed _) (fixed _))))
    · exact ct
    · exact num_and (fixed d) (num_and ct (fixed _))
    · exact num_and (fixed d) (num_or (num_neg cp) (fixed _))
  refine ⟨F,k,fun n => ?_,fun n X M m x => ?_⟩
  · rintro ((_ | _) | (_ | ⟨(_ | _),i⟩))
    · exact ⟨nc.1,nd.1,(nt n).1⟩
    · exact ⟨nc.1,nd.1,(nt n).1,(nw _).1,(nw _).1⟩
    · exact (nt n).1
    · exact ⟨nd.1,(nt n).1,(nw _).1⟩
    · exact ⟨nd.1,invert_rank _ _ (np n).1,(nw _).1⟩
  let y := fun i => Mu.disj (invert (p n)) (w (!i))
  let s := lit o M x
  let D := tracks U r B q n M.edge x
  have ex := graph_exceptions D s
  have cl : interp M c Empty.elim x ↔ ¬ exclusiveBits s := ec X M x
  by_cases k : exclusiveBits s
  · have db : interp M d Empty.elim x ↔ readBase D s := ed X M x m k
    have tb : interp M (t n) Empty.elim x ↔ readPair D s := et n X M x m k
    have wb : ∀ i, interp M (w i) Empty.elim x ↔ differentAt D s i :=
      fun i => ew i X M x m k
    have pb : interp M (invert (p n)) Empty.elim x ↔ ¬ readPair D s :=
      (invert_closed M (p n) x).trans (not_congr (ep n X M x m k))
    refine ⟨(or_congr cl (or_congr db tb)).trans ex.1.symm,
      (or_congr cl (and_congr db (and_congr tb (and_congr (wb false) (wb true))))).trans ex.2.symm,?_⟩
    have eq : flagsOf ((sampleAt M (circuit c d (t n) w y)).label x) = direct D s := by
      have he : ∀ i, (interp M d Empty.elim x ∧ interp M (t n) Empty.elim x ∧
          interp M (w (!i)) Empty.elim x) ↔ (direct D s).H i :=
        fun i => and_congr db (and_congr tb (wb _))
      have re : ∀ i, (interp M d Empty.elim x ∧ interp M (y i) Empty.elim x) ↔
          (direct D s).R i := fun i => and_congr db (or_congr pb (wb _))
      exact congr (congr (congrArg Flags.mk (propext tb)) (funext fun i => propext (he i)))
        (funext fun i => propext (re i))
    rw [eq]
    apply direct_table
    intro l full cert f g
    have sound := track_sound B q h n (reachable_serial m x) (sideRoot _ x)
    obtain ⟨z,r'⟩ := some_resolution (reachable_serial m x) (sideRoot _ x)
    exact dis n _ (projected D sound full cert f z r') (projected D sound full cert g z r')
  · have top : display U r B q o n M x = .top := ex.2.mpr (Or.inl k)
    rw [top]
    exact ⟨iff_of_true (Or.inl (cl.mpr k)) (by decide),iff_of_true (Or.inl (cl.mpr k)) rfl,
      fun f e => by contradiction⟩


include al in
theorem covered_queries (width : 3 ≤ J.width) (h : Witnesses B q V)
    (n : ℕ) (cover : boxFamily U r (V n)) :
    ∃ H : Feed J J Bool, (∀ i, Green (H i)) ∧
      ∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
        Consistent (display U r B q o n M x) ((sampleAt M H).label x) := by
  let Z := Letter (up J)
  obtain ⟨c,nc,ec⟩ := collision_query Z J o
  obtain ⟨d,nd,ed⟩ := base_query Z o U r (fun _ => false)
  obtain ⟨t,ct,nt,et⟩ := rows_query U r B q al o width
  choose w nw ew using fun i => difference_query Z J o (fun y => y.1.1) i
  obtain ⟨T,f,Y,u,v,g⟩ := cover
  choose y ny ey using fun i => base_query Z o (Y i) (u i) (v i)
  refine ⟨circuit c d (t n) w y,circuit_ready nc nd (nt n) nw ny,fun X M m x => ?_⟩
  let s := lit o M x
  let D := tracks U r B q n M.edge x
  let F := region Y u v (reachableSide M.edge x) (sideRoot M.edge x)
  have ex := graph_exceptions D s
  have cl : interp M c Empty.elim x ↔ ¬ exclusiveBits s := ec X M x
  by_cases k : exclusiveBits s
  · have db : interp M d Empty.elim x ↔ readBase D s := ed X M x m k
    have tb : interp M (t n) Empty.elim x ↔ readPair D s := et n X M x m k
    have wb : ∀ i, interp M (w i) Empty.elim x ↔ differentAt D s i :=
      fun i => ew i X M x m k
    have yb : ∀ i, interp M (y i) Empty.elim x ↔
        ∃ l, (∀ z, s z (.inl (l z))) ∧ F i l := fun i => ey i X M x m k
    refine ⟨(or_congr cl (or_congr db tb)).trans ex.1.symm,
      (or_congr cl (and_congr db (and_congr tb (and_congr (wb false) (wb true))))).trans ex.2.symm,?_⟩
    have eq : flagsOf ((sampleAt M (circuit c d (t n) w y)).label x) = graphFlags D F s := by
      have he : ∀ i, (interp M d Empty.elim x ∧ interp M (t n) Empty.elim x ∧
          interp M (w (!i)) Empty.elim x) ↔ (graphFlags D F s).H i :=
        fun i => and_congr db (and_congr tb (wb _))
      have re : ∀ i, (interp M d Empty.elim x ∧ interp M (y i) Empty.elim x) ↔
          (graphFlags D F s).R i := fun i => and_congr db (yb _)
      exact congr (congr (congrArg Flags.mk (propext tb)) (funext fun i => propext (he i)))
        (funext fun i => propext (re i))
    rw [eq]
    exact guarded_table D (g _ _ (reachable_serial m x) _) (track_sound B q h n (reachable_serial m x) _) s
  · have top : display U r B q o n M x = .top := ex.2.mpr (Or.inl k)
    rw [top]
    exact ⟨iff_of_true (Or.inl (cl.mpr k)) (by decide),iff_of_true (Or.inl (cl.mpr k)) rfl,
      fun f e => by contradiction⟩


def liveSpec (n : ℕ) (t : Probe J (Letter (up J))) :=
  t.ranked Empty.elim ∧ ∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
    interp M t Empty.elim x ↔ liveGame U r B q n M x

theorem uniform_presentation (width : 3 ≤ J.width) (h : Witnesses B q V)
    (dis : ∀ n t, V n false t → ¬ V n true t) :
    ∃ t : ℕ → Probe J (Letter (up J)), Numbered al t ∧ ∀ n, liveSpec U r B q n (t n) := by
  obtain ⟨H,c,k,f⟩ := numbered_queries U r B q Finset.univ.toList al width h dis
  obtain ⟨p,g,w⟩ := circuit_formula width
  exact ⟨fun n => insertQueries (H n) p,insert_comp al H c p Empty.elim,fun n =>
    ⟨(insert_ready (H n) (R := Eq) (fun i => ⟨k n i,positive_eq _⟩) p Empty.elim g.1).1,
    fun X M m => w X M m (H n) _ (f n X M m)⟩⟩

include al in
theorem live_positive (width : 3 ≤ J.width) (h : Witnesses B q V)
    (n : ℕ) (cover : boxFamily U r (V n)) :
    ∃ t : Probe J (Letter (up J)), Green t ∧ liveSpec U r B q n t := by
  obtain ⟨H,k,f⟩ := covered_queries U r B q Finset.univ.toList al width h n cover
  obtain ⟨p,g,w⟩ := circuit_formula width
  have ok := insert_ready H k p Empty.elim g.1
  exact ⟨_,ok,ok.1,fun X M m => w X M m H _ (f X M m)⟩

end SerialProof
end Index
