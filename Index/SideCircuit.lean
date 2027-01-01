module
public import Index.SideCertificate
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open Mark
variable {L : Bool → Band} {S T : Bool → Type}

def circuit (c d a : Probe J Z) (w u : Bool → Probe J Z) : Channels → Probe J Z
  | .inl false => .disj c (.disj d a)
  | .inl true => .disj c (.conj d (.conj a (.conj (w false) (w true))))
  | .inr none => a
  | .inr (some (false,i)) => .conj d (.conj a (w (!i)))
  | .inr (some (true,i)) => .conj d (u i)

def Green (p : Probe J Z) := Ready Empty.elim (varyBit (· ≤ ·)) p

theorem green_and {p q : Probe J Z} (h : Green p) (k : Green q) : Green (.conj p q) :=
  ⟨⟨h.1,k.1⟩,h.2,k.2⟩
theorem green_or {p q : Probe J Z} (h : Green p) (k : Green q) : Green (.disj p q) :=
  ⟨⟨h.1,k.1⟩,h.2,k.2⟩

theorem circuit_ready {c d a : Probe J Z} {w u : Bool → Probe J Z}
    (n : Green c) (h : Green d) (k : Green a) (r : ∀ i, Green (w i)) (s : ∀ i, Green (u i)) :
    ∀ i, Green (circuit c d a w u i) := by
  rintro ((_ | _) | (_ | ⟨(_ | _),i⟩))
  · exact green_or n (green_or h k)
  · exact green_or n (green_and h (green_and k (green_and (r _) (r _))))
  · exact k
  · exact green_and h (green_and k (r _))
  · exact green_and h (s _)

def Consistent (v : Value) (l : Notice J) :=
  (l.2 (.inl false) ↔ v ≠ .bottom) ∧ (l.2 (.inl true) ↔ v = .top) ∧
    ∀ f, v = .letter f → Table f (flagsOf l)

def region (Y : ∀ i, Test J A (T i)) (u : ∀ i, T i) (v : ∀ i, Mode J (T i))
    (e : Edges X) (x : X) (i : Bool) (l : X → A) :=
  Win (mixed e l (Y i) (v i)) true (x,u i)

variable (U : Test J A Q) (r : Q) (a : Mode J Q)
    (B : ∀ i, Test (L i) A (S i)) (q : ∀ i, S i) (b : ∀ i, Mode (L i) (S i))
    (Y : ∀ i, Test J A (T i)) (u : ∀ i, T i) (v : ∀ i, Mode J (T i))

def OnAll :=
  ∀ (X : Type) (e : Edges X), FullEdges e → ∀ x,
    Covers (fun l => Win (mixed e l U a) true (x,r))
      (region' B q b e x) (region Y u v e x)
where
  region' (H : ∀ i, Test (L i) A (S i)) (k : ∀ i, S i) (m : ∀ i, Mode (L i) (S i))
      {X : Type} (g : Edges X) (z : X) (i : Bool) (l : X → A) :=
    Win (mixed g l (H i) (m i)) true (z,k i)

noncomputable def reading (o : List (Bit A (Tape A L S))) (M : LampFrame Z X) (x : X) :=
  graphDecode (sides U r a B q M.edge x) (lit o M x)

theorem construct_queries [Fintype A] [Fintype Q] [∀ i, Fintype (S i)] [∀ i, Fintype (T i)]
    (width : 3 ≤ J.width) (o : List (Bit A (Tape A L S)))
    (h : OnAll U r a B q b Y u v) :
    ∃ H : Feed J J Bool, (∀ i, Green (H i)) ∧
      ∀ (X : Type) (M : LampFrame (Letter (up J)) X), FullEdges M.edge → ∀ x,
        Consistent (reading U r a B q o M x) ((sampleAt M H).label x) := by
  let Z := Letter (up J)
  obtain ⟨c,nc,ec⟩ := collision_query Z J o
  obtain ⟨d,nd,ed⟩ := base_query Z o U r a
  obtain ⟨t,nt,et⟩ := pair_query Z o B q width
  choose w nw ew using fun i => difference_query Z J o Prod.fst i
  choose y ny ey using fun i => base_query Z o (Y i) (u i) (v i)
  refine ⟨circuit c d t w y,circuit_ready nc nd nt nw ny,fun X M m x => ?_⟩
  let s := lit o M x
  let D := sides U r a B q M.edge x
  let F := region Y u v (reachableSide M.edge x) (sideRoot M.edge x)
  have ex := graph_exceptions D s
  have cl : interp M c Empty.elim x ↔ ¬ exclusiveBits s := ec X M x
  by_cases k : exclusiveBits s
  · have db : interp M d Empty.elim x ↔ readBase D s := ed X M x m k
    have tb : interp M t Empty.elim x ↔ readPair D s := et X M x m k
    have wb : ∀ i, interp M (w i) Empty.elim x ↔ differentAt D s i :=
      fun i => ew i X M x m k
    have yb : ∀ i, interp M (y i) Empty.elim x ↔
        ∃ l, (∀ z, s z (.inl (l z))) ∧ F i l := fun i => ey i X M x m k
    refine ⟨(or_congr cl (or_congr db tb)).trans ex.1.symm,
      (or_congr cl (and_congr db (and_congr tb (and_congr (wb false) (wb true))))).trans ex.2.symm,?_⟩
    have eq : flagsOf ((sampleAt M (circuit c d t w y)).label x) = graphFlags D F s := by
      have he : ∀ i, (interp M d Empty.elim x ∧ interp M t Empty.elim x ∧
          interp M (w (!i)) Empty.elim x) ↔ (graphFlags D F s).H i :=
        fun i => and_congr db (and_congr tb (wb _))
      have re : ∀ i, (interp M d Empty.elim x ∧ interp M (y i) Empty.elim x) ↔
          (graphFlags D F s).R i := fun i => and_congr db (yb _)
      exact congr (congr (congrArg Flags.mk (propext tb)) (funext fun i => propext (he i)))
        (funext fun i => propext (re i))
    rw [eq]
    exact graph_table D (h _ _ (reachable_serial m x) _) (side_sound U r a B q b m _) s
  · have top : reading U r a B q o M x = .top := ex.2.mpr (Or.inl k)
    rw [top]
    exact ⟨iff_of_true (Or.inl (cl.mpr k)) (by decide),iff_of_true (Or.inl (cl.mpr k)) rfl,
      fun f e => by contradiction⟩

end SerialProof
end Index
