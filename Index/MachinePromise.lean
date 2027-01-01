module
public import Index.SpineTables
@[expose] public section
namespace Index
namespace Compile
variable {J : Band} {Q G : Type} [Listable Q] [Listable G]

def Domain (J : Band) (M : MachineRule Q G) := wordTree J (Legal Vertex (Edge M))
def Positives (J : Band) (M : MachineRule Q G) := wordTree J (Tagged (Starts M))
def Negatives (J : Band) (_M : MachineRule Q G) :=
  wordTree J (Tagged (Errors (Q := Q) (G := G)))

def forcedTerms (M : MachineRule Q G) (H : Headers J (Letter J)) (b : Bool)
    (t : Board J) :=
  ∃ x : Term J (Domain J M), Signed (Positives J M) (Negatives J M) b x ∧ render H x = t

def domainCode (J : Band) (M : MachineRule Q G) : FixedTable (larger J) (Domain J M) :=
  wordCode J (legal_plan M)

def startCode (J : Band) (M : MachineRule Q G) : FixedTable (larger J) (Positives J M) :=
  wordCode J (tagged_plan (plan_start M))

def errorCode (J : Band) (M : MachineRule Q G) : FixedTable (larger J) (Negatives J M) :=
  wordCode J (tagged_plan (plan_errors Q G))

theorem mode_separator (J : Band) (M : MachineRule Q G) (b : Bool) :
    ∃ L, Recognizes J L ∧ (∀ t, Positives J M t → (L t ↔ false = b)) ∧
      (∀ t, Negatives J M t → (L t ↔ true = b)) := by
  let _ := enumerated (listing Q)
  let _ := enumerated (listing G)
  let B := firstMode Q G b
  refine ⟨_,above_test B J,?_,?_⟩
  · rintro _ ⟨_,⟨i,_,⟨l,x,y,_,rfl⟩,rfl⟩,p⟩
    simp only [above_exact B p,below_tag,exists_eq_left]
    exact mode_exact _ _ _
  · rintro _ ⟨_,⟨i,_,⟨c,l,j,x,k,y,u,v,_,_,rfl⟩,rfl⟩,p⟩
    simp only [above_exact B p,below_tag,exists_eq_left]
    exact mode_exact _ _ _

theorem valid_promise (J : Band) (M : MachineRule Q G) :
    (∀ t, Positives J M t ∨ Negatives J M t → Domain J M t) ∧
    (∀ t, Positives J M t → ¬ Negatives J M t) ∧
    (∃ L, Recognizes J L ∧ Separates (Positives J M) (Negatives J M) L) ∧
    (∃ L, Recognizes J L ∧ Separates (Negatives J M) (Positives J M) L) := by
  obtain ⟨L,h,s,t⟩ := mode_separator J M false
  obtain ⟨K,g,u,v⟩ := mode_separator J M true
  have a : Separates (Positives J M) (Negatives J M) L :=
    ⟨fun x p => (s x p).mpr rfl,fun x n r => Bool.false_ne_true ((t x n).mp r).symm⟩
  refine ⟨?_,fun x p n => a.2 x n (a.1 x p),⟨L,h,a⟩,K,g,fun x n => (v x n).mpr rfl,
    fun x p r => Bool.false_ne_true ((u x p).mp r)⟩
  rintro _ (⟨z,⟨i,x,p,rfl⟩,d⟩|⟨z,⟨i,x,p,rfl⟩,d⟩)
  · exact ⟨_,Or.inl ⟨i,x,start_vertex M _ p,rfl⟩,d⟩
  · exact ⟨_,Or.inl ⟨i,x,error_vertex _ p,rfl⟩,d⟩

def enlargedLeaf (J : Band) (_ : MachineRule Q G) : Board J → Prop :=
  Above (Vertex (Q := Q) (G := G))


theorem enlarged_sub (J : Band) (M : MachineRule Q G) (t : Board J) (h : Domain J M t) :
    enlargedLeaf J M t := by
  obtain ⟨z,l,p⟩ := h
  let B := readerFor (plan_vertex Q G)
  have eq : Reads B.reader = Vertex := funext fun x => propext (reader_for (plan_vertex Q G) x)
  unfold enlargedLeaf
  rw [← eq,above_exact B.reader p,eq]
  rcases l with ⟨i,x,v,rfl⟩|⟨x,y,v,_,e,rfl⟩
  · exact ⟨x,(below_tag _ _ _).mpr rfl,v⟩
  · have len := e.elim (congrArg List.length) (edge_length M x y)
    exact ⟨x,(below_edge x x y len).mpr (Or.inl rfl),v⟩

theorem enlarged_bits (J : Band) (M : MachineRule Q G) (h : Halts M) :
    ∃ L : Bool → Board J → Prop, (∀ i, Recognizes J (L i)) ∧
    (∀ t, enlargedLeaf J M t → ∃ i, L i t) ∧
    ∀ t, Domain J M t → ∃ i, (Positives J M t → i = true) ∧ (Negatives J M t → i = false) ∧
      ∀ j, L j t ↔ j = i := by
  let _ := enumerated (listing Q)
  let _ := enumerated (listing G)
  obtain ⟨Y,fin,B,inv⟩ := (invariant_iff M).mp h
  let L := fun i : Bool => if i then Above (J := J) (Reads B) else Above (Reads (flipReader B))
  refine ⟨L,?_,?_,partition_leaf ?_ ?_ ?_⟩
  · intro i
    cases i
    · exact above_test _ _
    · exact above_test _ _
  · rintro t ⟨k,x,r,_⟩
    by_cases m : Reads B x
    · exact ⟨true,k,x,r,m⟩
    · exact ⟨false,k,x,r,m⟩
  · rintro _ ⟨_,⟨i,x,r,rfl⟩,p⟩
    exact (above_exact B p).mpr ⟨x,(below_tag _ _ _).mpr rfl,inv.1 x r⟩
  · rintro _ ⟨_,⟨i,x,r,rfl⟩,p⟩
    exact (above_exact (flipReader B) p).mpr ⟨x,(below_tag _ _ _).mpr rfl,inv.2.1 x r⟩
  · rintro _ ⟨z,m,p⟩
    simp only [L,Bool.false_eq_true,ite_false,ite_true]
    rw [above_exact B p,above_exact (flipReader B) p]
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

theorem partition_iff (J : Band) (M : MachineRule Q G) :
    Partition J (Domain J M) (Positives J M) (Negatives J M) ↔ Halts M := by
  let _ := enumerated (listing Q)
  let _ := enumerated (listing G)
  constructor
  · intro p
    exact (invariant_iff M).mpr (extract_invariant (edge_length M) error_vertex p)
  · intro h
    obtain ⟨L,r,_,bits⟩ := enlarged_bits J M h
    have sub := (valid_promise J M).1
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

theorem partition_instance (J : Band) (M : MachineRule Q G) :
    let d := domainCode J M
    let s := startCode J M
    let t := errorCode J M
    (∀ x, Accept s.test s.start x ∨ Accept t.test t.start x → Accept d.test d.start x) ∧
    (∀ x, Accept s.test s.start x → ¬ Accept t.test t.start x) ∧
    ((∃ i j, partitionSearch (listing _) J (forgetBand d) (forgetBand s) (forgetBand t) i j = true)
      ↔ Halts M) := by
  intro d s t
  simp only [d.spec,s.spec,t.spec,partition_search,partition_iff,and_true]
  exact ⟨(valid_promise J M).1,(valid_promise J M).2.1⟩

end Compile
end Index
