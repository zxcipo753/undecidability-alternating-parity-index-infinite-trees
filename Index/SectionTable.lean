module
public import Index.Antichain
public import Index.Translation
@[expose] public section
namespace Index
variable {J : Band} {A Q : Type} {B : Test J A Q}

-- The table of realized state vectors is the only information needed
-- about the right language. The realization query itself is semantic.
def Realizations (B : Test J A Q) (V : Tree A → Prop) (real : (Q → Bool) → Bool) :=
  ∀ v, real v = true ↔ ∃ y, V y ∧ ∀ i, v i = true ↔ Accept B i y

def sectionRead [DecidableEq Q] (b : BoolTable B) (st : Listing Q) (q : Q) (a : A)
    (real : (Q → Bool) → Bool) (r : Option Q) (x : A) (w : Atom J (Option Q) → Bool) :=
  let left := fun i => b.read i x (fun z => w (z.1,some z.2.1,z.2.2))
  match r with
  | some i => left i
  | none => (assignments st.states).any (fun v => real v &&
      b.read q a (fun z => if z.1 then v z.2.1 else left z.2.1))

theorem section_read_exact [DecidableEq Q] (b : BoolTable B) (st : Listing Q) (q : Q) (a : A)
    {V : Tree A → Prop} {real : (Q → Bool) → Bool} (ok : Realizations B V real)
    (r : Option Q) (x : A) (w : Atom J (Option Q) → Bool) :
    sectionRead b st q a real r x w = true ↔
      (rootTest B (sectionFn B q a V)).delta r x (fun z => w z = true) := by
  classical
  cases r with
  | some i => exact b.spec i x _
  | none =>
    let left := fun i => b.read i x (fun z => w (z.1,some z.2.1,z.2.2))
    let p := fun i => B.delta i x (fun z => w (z.1,some z.2.1,z.2.2) = true)
    have eq : ∀ (v : Q → Bool) (y : Tree A), (∀ i, v i = true ↔ Accept B i y) →
        (b.read q a (fun z => if z.1 then v z.2.1 else left z.2.1) = true ↔
         B.delta q a (fun z => if z.1 then Accept B z.2.1 y else p z.2.1)) := by
      intro v y e
      rw [b.spec]
      apply iff_of_eq
      apply congrArg
      funext z
      apply propext
      cases t : z.1
      · exact b.spec _ _ _
      · exact e _
    simp only [sectionRead,List.any_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨v,_,m,l⟩
      obtain ⟨y,h,e⟩ := (ok v).mp m
      exact ⟨y,h,(eq v y e).mp l⟩
    · rintro ⟨y,h,l⟩
      obtain ⟨v,m,e⟩ := assignments_cover st.states (fun i => decide (Accept B i y))
      have spec : ∀ i, v i = true ↔ Accept B i y :=
        fun i => by rw [e i (st.all i),decide_eq_true_eq]
      exact ⟨v,m,(ok v).mpr ⟨y,h,spec⟩,(eq v y spec).mpr l⟩

def section_table [DecidableEq Q] (b : BoolTable B) (st : Listing Q) (q : Q) (a : A)
    {V : Tree A → Prop} {real : (Q → Bool) → Bool} (ok : Realizations B V real) :
    BoolTable (rootTest B (sectionFn B q a V)) :=
  ⟨sectionRead b st q a real,section_read_exact b st q a ok⟩

theorem section_language (B : Test J A Q) (q : Q) (a : A) (V : Tree A → Prop) (x : Tree A) :
    Accept (rootTest B (sectionFn B q a V)) none x ↔ ∃ y, V y ∧ Accept B q (joinAt a x y) := by
  simp only [root_exact,sectionFn,join_exact]

end Index
