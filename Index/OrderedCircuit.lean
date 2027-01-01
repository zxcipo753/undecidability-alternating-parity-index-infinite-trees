module
public import Index.OrderedFlags
public import Index.OrderedGame
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
open SyntaxCode Effective

variable {L : Bool → Band} {S : Bool → Type}
    (U : Test J (Ink K W) Q) (r : Q)
    (B : ∀ i, Test (L i) (Annotated K W) (S i)) (q : ∀ i, S i)
    {V : ℕ → Bool → Page K W → Prop}


variable (o : List (Cost.Port K W (Ledger K W L S)))
variable [Fintype W] [Fintype Q] [∀ i, Fintype (S i)] (al : Listing (Letter (up K) × Bool))

theorem numbered_queries (width : 3 ≤ J.width) (ord : OrderedTest below U)
    (h : Witnesses B q V) (nm : ∀ n, NoMeet (Accept U r) (V n)) :
    ∃ H : ℕ → Feed K J Bool, (∀ i, Numbered al (fun n => H n i)) ∧
      (∀ n i, (H n i).ranked Empty.elim) ∧
      ∀ n (X : Type) (M : LampFrame (Letter (up K)) X), FullEdges M.edge → ∀ x,
        ValidPoint false (decoded U r B q o n M x) ((sampleAt M (H n)).label x) := by
  let Z := Letter (up K)
  obtain ⟨c,nc,ec⟩ := fault_query Z J o
  obtain ⟨d,nd,ed⟩ := read_query Z o U r (fun _ => false) ord
  obtain ⟨t,ct,nt,et⟩ := rows_query U r B q al o width
  choose w nw ew using fun i => mismatch_query Z J o (fun y => y.1.1) i
  obtain ⟨p,cp,np,ep⟩ := rows_query U r B q al o (G := up J) width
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
  let T := tracks U r B q n M.edge x
  let s := SerialProof.lit o M x
  refine query_ok (T := T) (s := s) (decoded_good U r B q o h n (nm n) M m x) (ec X M x) ?_
  intro k
  have v := clear_of_good s k
  refine ⟨ed X M x k,et n X M x m v,fun i => ew i X M x,?_⟩
  have e (i) : interp M (Mu.disj (invert (p n)) (w (!i))) Empty.elim x ↔ Cost.plain (signals T s) i :=
    or_congr ((invert_closed M (p n) x).trans (not_congr (ep n X M x m v))) (ew _ X M x)
  change Accurate (signals T s) (fun i => interp M (Mu.disj (invert (p n)) (w (!i))) Empty.elim x)
  rw [show (fun i => interp M (Mu.disj (invert (p n)) (w (!i))) Empty.elim x) =
    Cost.plain (signals T s) from funext fun i => propext (e i)]
  exact plain_accurate (decoded_good U r B q o h n (nm n) M m x)

include al in
theorem positive_queries (width : 3 ≤ J.width) (ord : OrderedTest below U)
    (h : Witnesses B q V) (nm : ∀ n, NoMeet (Accept U r) (V n))
    (n : ℕ) (cover : boxFamily U r (V n)) :
    ∃ H : Feed K J Bool, (∀ i, Green (H i)) ∧
      ∀ (X : Type) (M : LampFrame (Letter (up K)) X), FullEdges M.edge → ∀ x,
        ValidPoint false (decoded U r B q o n M x) ((sampleAt M H).label x) := by
  let Z := Letter (up K)
  obtain ⟨c,nc,ec⟩ := fault_query Z J o
  obtain ⟨d,nd,ed⟩ := read_query Z o U r (fun _ => false) ord
  obtain ⟨t,ct,nt,et⟩ := rows_query U r B q al o width
  choose w nw ew using fun i => mismatch_query Z J o (fun y => y.1.1) i
  obtain ⟨Y,f,C,u,b,ok,g⟩ := cover
  choose y ny ey using fun i => read_query Z o (C i) (u i) (b i) (ok i)
  refine ⟨circuit c d (t n) w y,circuit_ready nc nd (nt n) nw ny,fun X M m x => ?_⟩
  let T := tracks U r B q n M.edge x
  let s := SerialProof.lit o M x
  refine query_ok (T := T) (s := s) (decoded_good U r B q o h n (nm n) M m x) (ec X M x) ?_
  intro k
  have v := clear_of_good s k
  refine ⟨ed X M x k,et n X M x m v,fun i => ew i X M x,?_⟩
  let P := region C u b (reachableSide M.edge x) (sideRoot _ x)
  have eq : (fun i => interp M (y i) Empty.elim x) = fun i => readAt (P i) s :=
    funext fun i => propext (ey i X M x k)
  rw [eq]
  exact signal_accurate T s (g _ _ (reachable_serial m x) _) (mixed_grow ord (fun _ => false) _ _ _)
    (fun i => mixed_grow (ok i) (b i) _ _ _)
    (track_sound B q h n (reachable_serial m x) _)

include al in
theorem raw_queries (width : 3 ≤ J.width) (ord : OrderedTest below U)
    (h : Witnesses B q V) (nm : ∀ n, NoMeet (Accept U r) (V n)) (n : ℕ) :
    ∃ H : Feed K J Bool, (∀ i, Green (H i)) ∧
      ∀ (X : Type) (M : LampFrame (Letter (up K)) X), FullEdges M.edge → ∀ x,
        ValidPoint true (decoded U r B q o n M x) ((sampleAt M H).label x) := by
  let Z := Letter (up K)
  obtain ⟨c,nc,ec⟩ := fault_query Z J o
  obtain ⟨d,nd,ed⟩ := read_query Z o U r (fun _ => false) ord
  obtain ⟨t,ct,nt,et⟩ := rows_query U r B q al o width
  choose w nw ew using fun i => mismatch_query Z J o (fun y => y.1.1) i
  let y := fun _ : Bool => (Mu.atom (fun _ => true) : Probe J Z)
  refine ⟨circuit c d (t n) w y,circuit_ready nc nd (nt n) nw (fun _ => ⟨trivial,fun _ _ _ _ => rfl⟩),
    fun X M m x => ?_⟩
  let T := tracks U r B q n M.edge x
  let s := SerialProof.lit o M x
  refine query_ok (T := T) (s := s) (decoded_good U r B q o h n (nm n) M m x) (ec X M x) ?_
  intro k
  have v := clear_of_good s k
  refine ⟨ed X M x k,et n X M x m v,fun i => ew i X M x,?_⟩
  exact fun _ => rfl
end OrderedGraph
end Index
