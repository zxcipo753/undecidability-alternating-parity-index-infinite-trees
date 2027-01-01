module
public import Index.Presentation
public import Index.SectionTable
@[expose] public section
namespace Index

variable {J K : Band} {A Q S R G : Type} {B : Test K A R} {V L N : Tree A → Prop}

def rephrase (p : Presentation L) (e : ∀ t, L t ↔ N t) : Presentation N :=
  ⟨p.band,p.State,p.states,p.test,p.table,p.start,fun t => (p.spec t).trans (e t)⟩

def vectorBit (st : Listing R) (b : BoolTable B) (v : R → Bool) (i : R) :
    Presentation (fun t => v i = true ↔ Accept B i t) :=
  if e : v i = true then rephrase (present st b i) (by intro t; simp [e])
  else rephrase (negatePresentation (present st b i)) (by intro t; simp [e])

def vectorQuery (st : Listing R) (b : BoolTable B) (p : Presentation V) (v : R → Bool) :
    (l : List R) → Presentation (fun t => V t ∧ ∀ i ∈ l, v i = true ↔ Accept B i t)
  | [] => rephrase p (by intro t; simp)
  | i::l => rephrase (conjoin (vectorBit st b v i) (vectorQuery st b p v l))
      (by intro t; simp only [List.forall_mem_cons]; tauto)

def realizedBits (al : Listing A) (st : Listing R) (b : BoolTable B) (p : Presentation V)
    (v : R → Bool) : Bool := hasTree al (vectorQuery st b p v st.states)

theorem realized_exact (al : Listing A) (st : Listing R) (b : BoolTable B) (p : Presentation V) :
    Realizations B V (realizedBits al st b p) := by
  intro v
  rw [realizedBits,has_tree]
  exact exists_congr (fun t => and_congr_right (fun _ =>
    ⟨fun a i => a i (st.all i),fun a i _ => a i⟩))

def computedSection (al : Listing A) (st : Listing R) (b : BoolTable B) (p : Presentation V)
    (q : R) (a : A) : BoolTable (rootTest B (sectionFn B q a V)) :=
  letI := st.eq
  section_table b st q a (realized_exact al st b p)

def sectionPresentation (al : Listing A) (st : Listing R) (b : BoolTable B)
    (p : Presentation V) (q : R) (a : A) :
    Presentation (fun x => ∃ y, V y ∧ Accept B q (joinAt a x y)) :=
  ⟨K,Option R,listOption st,_,computedSection al st b p q a,none,section_language B q a V⟩

theorem computed_section_exact (al : Listing A) (st : Listing R) (b : BoolTable B)
    (p : Presentation V) (q : R) (a : A) (r : Option R) (x : A)
    (w : Atom K (Option R) → Bool) :
    (computedSection al st b p q a).read r x w = true ↔
      (rootTest B (sectionFn B q a V)).delta r x (fun z => w z = true) :=
  (computedSection al st b p q a).spec _ _ _

theorem stop_before (M : MachineRule Q G) {n : ℕ} (h : computation M n = none) :
    ∃ j < n, ∃ x, computation M j = some x ∧ stepConfig M x = none := by
  induction n with
  | zero => contradiction
  | succ i ih =>
    change (computation M i).bind (stepConfig M) = none at h
    cases e : computation M i with
    | none =>
      obtain ⟨j,l,r⟩ := ih e
      exact ⟨j,by omega,r⟩
    | some x =>
      rw [e] at h
      exact ⟨i,Nat.lt_succ_self _,x,e,h⟩

-- The second input is a finite presentation of V₁. No separator
-- witness or decision about the simulated machine enters the computation.
theorem effective_sections [Fintype Q] [Fintype G] [Fintype R] (M : MachineRule Q G)
    {D : Test K (Letter J) R} (st : Listing R) (b : BoolTable D) (q : R) (a : Letter J)
    (p : Presentation (forcedTerms M (tags J) true))
    (test : Recognizes J (Accept D q))
    (diag : ∀ x, prescribed J M x → Accept D q (joinAt a x x))
    (miss : ∀ x y, forcedTerms M (tags J) false x → forcedTerms M (tags J) true y →
      ¬ Accept D q (joinAt a x y)) :
    let V := forcedTerms M (tags J)
    let L := fun x => ∃ y, V true y ∧ Accept D q (joinAt a x y)
    let out := sectionPresentation (listPair listBool (listFin J.width)) st b p q a
    (∀ x, Accept out.test out.start x ↔ L x) ∧
      Recognizes J L ∧ Separates (V true) (V false) L ∧
      ∀ (I : Band) (S : Type) [Fintype S] (C : Test I (Letter J) S) (c : S),
        (∀ x, Accept C c x ↔ L x) →
        ∃ j < (Fintype.card S).choose (Fintype.card S / 2),
          ∃ x, computation M j = some x ∧ stepConfig M x = none := by
  intro V L out
  obtain ⟨recog,sep,_⟩ := sections_prescribed M D q a test diag miss
  exact ⟨out.spec,recog,sep,fun _ _ _ C c e =>
    stop_before M (section_sperner M D q a test diag miss C c e)⟩

end Index
