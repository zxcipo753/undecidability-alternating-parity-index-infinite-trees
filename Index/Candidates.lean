module
public import Index.EffectiveSections
@[expose] public section
namespace Index
variable {A Q : Type} {J : Band} {n : ℕ}

abbrev Matrix (J : Band) (A : Type) (n : ℕ) :=
  Fin n × A × (Atom J (Fin n) → Bool) → Bool

def matrices (al : Listing A) (J : Band) (n : ℕ) : Listing (Matrix J A n) :=
  listBits (listPair (listFin n) (listPair al
    (listBits (listPair listBool (listPair (listFin n) (listFin J.width))))))

-- A bit selects a conjunction of atoms. Taking its upward closure
-- enumerates positive transitions without accepting ill-formed tables.
def matrixTest (rel : A → A → Bool) (m : Matrix J A n) : Test J A (Fin n) where
  delta q a P := ∃ b v, rel b a = true ∧ m (q,b,v) = true ∧ ∀ z, v z = true → P z
  mono _ _ _ _ h := fun ⟨b,v,r,y,w⟩ => ⟨b,v,r,y,fun z a => h z (w z a)⟩

def matrixTable (al : Listing A) (rel : A → A → Bool) (m : Matrix J A n) :
    BoolTable (matrixTest rel m) where
  read q a w :=
    letI := enumerated al
    decide (∃ (b : A) (v : Atom J (Fin n) → Bool), rel b a = true ∧ m (q,b,v) = true ∧
      ∀ z, v z = true → w z = true)
  spec _ _ _ := by
    let _ := enumerated al
    exact decide_eq_true_iff

def candidate (al : Listing A) (rel : A → A → Bool) (m : Matrix J A n) (q : Fin n) :=
  present (listFin n) (matrixTable al rel m) q

theorem matrix_order {rel : A → A → Bool}
    (trans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true)
    (m : Matrix J A n) :
    OrderedTest (fun a b => rel a b = true) (matrixTest rel m) := by
  rintro _ a b p _ ⟨c,v,h,w,l⟩
  exact ⟨c,v,trans _ _ _ h p,w,l⟩

theorem matrix_complete (rel : A → A → Bool) (refl : ∀ a, rel a a = true)
    [Fintype Q] (B : Test J A Q) (q : Q) (h : OrderedTest (fun a b => rel a b = true) B) :
    ∃ (m : Matrix J A (Fintype.card Q)) (s : Fin (Fintype.card Q)),
      ∀ t, Accept (matrixTest rel m) s t ↔ Accept B q t := by
  classical
  let e := Fintype.equivFin Q
  let castAtom := fun z : Atom J Q => (z.1,e z.2.1,z.2.2)
  let m : Matrix J A (Fintype.card Q) := fun z =>
    decide (B.delta (e.symm z.1) z.2.1 (fun w => z.2.2 (castAtom w) = true))
  refine ⟨m,e q,fun t => ?_⟩
  refine embed (run_bound B t) (H := run (matrixTest rel m) t) (fun v => (v.1,e v.2))
    (by rintro ⟨x,i⟩ ⟨y,j⟩; simp) ?_ ([],q)
  rintro ⟨u,i⟩ P
  let v := fun z => decide (exits J u P z)
  constructor
  · intro a
    refine ⟨t u,v,refl _,?_,fun _ k => of_decide_eq_true k⟩
    change decide (B.delta (e.symm (e i)) (t u) _) = true
    apply decide_eq_true
    rw [e.symm_apply_apply]
    exact B.mono _ _ _ _ (fun _ l => decide_eq_true l) a
  · rintro ⟨b,w,l,d,a⟩
    have loc : B.delta (e.symm (e i)) b (fun z => w (castAtom z) = true) :=
      of_decide_eq_true d
    rw [e.symm_apply_apply] at loc
    exact B.mono _ _ _ _ (fun z => a (castAtom z)) (h _ _ _ l _ loc)

abbrev Judge (A : Type) := ∀ L : Tree A → Prop, Presentation L → Bool

def candidateSearch (al : Listing A) (rel : A → A → Bool) (J : Band) (judge : Judge A)
    (n : ℕ) : Bool :=
  (matrices al J n).states.any fun m =>
    (List.finRange n).any fun q => judge _ (candidate al rel m q)

theorem candidate_search (al : Listing A) (rel : A → A → Bool)
    (refl : ∀ a, rel a a = true)
    (trans : ∀ a b c, rel a b = true → rel b c = true → rel a c = true)
    (J : Band) (judge : Judge A) (P : (Tree A → Prop) → Prop)
    (spec : ∀ L x, judge L x = true ↔ P L) :
    (∃ n, candidateSearch al rel J judge n = true) ↔
      ∃ L, OrderedLanguage (fun a b => rel a b = true) J L ∧ P L := by
  simp only [candidateSearch,List.any_eq_true,spec]
  constructor
  · rintro ⟨k,m,_,q,_,h⟩
    exact ⟨_,⟨Fin k,inferInstance,matrixTest rel m,q,matrix_order trans m,fun _ => Iff.rfl⟩,h⟩
  · rintro ⟨L,⟨S,f,B,q,mon,e⟩,a⟩
    obtain ⟨m,s,u⟩ := matrix_complete rel refl B q mon
    have eq : Accept (matrixTest rel m) s = L :=
      funext (fun t => propext ((u t).trans (e t)))
    exact ⟨_,m,(matrices al J _).all m,s,List.mem_finRange _,eq.symm ▸ a⟩

def ordinarySearch (al : Listing A) (J : Band) (judge : Judge A) :=
  letI := al.eq
  candidateSearch al (fun a b => decide (a = b)) J judge

theorem ordinary_search (al : Listing A) (J : Band) (judge : Judge A)
    (P : (Tree A → Prop) → Prop) (spec : ∀ L x, judge L x = true ↔ P L) :
    (∃ n, ordinarySearch al J judge n = true) ↔ ∃ L, Recognizes J L ∧ P L := by
  let _ := al.eq
  have h := candidate_search al (fun a b => decide (a = b)) (by simp)
    (by simp) J judge P spec
  have eq : (fun a b : A => decide (a = b) = true) = (· = ·) := by simp
  rw [eq] at h
  simpa only [ordinary_order,ordinarySearch] using h

def indexSearch (al : Listing A) (J : Band) {L : Tree A → Prop} (x : Presentation L) :=
  ordinarySearch al J (fun _ y => sameLanguage al y x)

theorem index_search (al : Listing A) (J : Band) {L : Tree A → Prop} (x : Presentation L) :
    (∃ n, indexSearch al J x n = true) ↔ Recognizes J L := by
  unfold indexSearch
  rw [ordinary_search al J _ (fun H => ∀ t, H t ↔ L t) (fun _ y => same_language al y x)]
  exact ⟨fun ⟨_,h,e⟩ => iff_language h e,fun h => ⟨L,h,fun _ => Iff.rfl⟩⟩

def positiveSearch (J : Band) {L : Tree Bool → Prop} (x : Presentation L) :=
  candidateSearch listBool (fun a b => decide (a ≤ b)) J (fun _ y => sameLanguage listBool y x)

theorem positive_search (J : Band) {L : Tree Bool → Prop} (x : Presentation L) :
    (∃ n, positiveSearch J x n = true) ↔ PositiveLetter J L := by
  let rel := fun a b : Bool => decide (a ≤ b)
  have r : ∀ a, rel a a = true := by decide
  have t : ∀ a b c, rel a b = true → rel b c = true → rel a c = true := by decide
  have h := candidate_search listBool rel r t J (fun _ y => sameLanguage listBool y x)
    (fun H => ∀ s, H s ↔ L s) (fun _ y => same_language listBool y x)
  apply h.trans
  constructor
  · rintro ⟨H,⟨S,f,B,q,m,e⟩,a⟩
    exact ⟨S,f,B,q,fun z => m z false true rfl,fun s => (e s).trans (a s)⟩
  · rintro ⟨S,f,B,q,m,e⟩
    refine ⟨L,⟨S,f,B,q,?_,e⟩,fun _ => Iff.rfl⟩
    rintro z (_|_) (_|_) p
    · exact fun _ => id
    · exact m z
    · exact (Bool.false_ne_true p).elim
    · exact fun _ => id

end Index
