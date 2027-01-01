module
public import Index.TreePrograms
@[expose] public section
namespace Index
namespace Effective

abbrev Key := Bool × ℕ × ℕ
abbrev Column := ℕ × ℕ × List Key
abbrev Raw := ℕ × ℕ × ℕ × ℕ × List Column
abbrev Shape := ℕ × ℕ × ℕ
def shape (r : Raw) : Shape := (r.1,r.2.1,r.2.2.1)
def sizeOfTest {A : Type} {L : Tree A → Prop} (x : Presentation L) : Shape :=
  (count x.states,x.band.lo,x.band.width)

def cells (z : Raw × Graph) : RowSet :=
  cross (List.range (z.2.1+1)) (List.range z.1.1)

def step (l : List ℕ) (a : ℕ) (r : ℕ → ℕ → Bool)
    (z : Raw × Graph) (v : Stack) (x : Cell) : Bool :=
  z.1.2.2.2.2.any fun c =>
    decide (c.1 = x.2) && r c.2.1 (labelId l a z.2 x.1) &&
    c.2.2.all fun u => (v[z.1.2.1 + u.2.2]?.getD []).contains
        (nextId z.2 x.1 u.1,u.2.1)

def evaluate (l : List ℕ) (a : ℕ) (r : ℕ → ℕ → Bool) (d : Raw) (g : Graph) :=
  solve (cells (d,g)) (step l a r (d,g)) (d.2.1+d.2.2.1)
    (g.2.1 % (g.1+1),d.2.2.2.1)

set_option maxHeartbeats 400000

theorem evaluate_rec (l : List ℕ) (a : ℕ) {r : ℕ → ℕ → Bool} (h : Primrec₂ r) :
    Primrec₂ (evaluate l a r) := by
  have hc : Primrec cells := by
    change Primrec (fun z => cells z)
    unfold cells
    program
  have hs : Primrec (fun z : (Raw × Graph) × Stack × Cell => step l a r z.1 z.2.1 z.2.2) := by
    unfold step labelId nextId
    program
    exact h.comp (by program) (by program)
  unfold Primrec₂ evaluate solve
  apply hasP
  · have task : Primrec (fun p : Raw × Graph => (p,(p.1.2.1+p.1.2.2.1,([] : Stack)))) := by
      program
    exact (answers_rec (b := step l a r) hc hs).comp task
  · program

variable {A : Type} {J : Band} {n : ℕ} {r : ℕ → ℕ → Bool}

def key {J : Band} {n : ℕ} (z : Atom J (Fin n)) : Key := (z.1,z.2.1.val,z.2.2.val)
def cellId {g : Graph} {n : ℕ} (x : World g × Fin n) : Cell := (x.1.val,x.2.val)

def Realizes (al : Listing A) (r : ℕ → ℕ → Bool) (rows : List Column)
    (B : Test J A (Fin n)) :=
  ∀ q a (P : Key → Prop), B.delta q a (fun z => P (key z)) ↔
    ∃ c ∈ rows, (c.1 = q.val ∧ r c.2.1 (letterId al a) = true) ∧ ∀ z ∈ c.2.2, P z

theorem evaluate_exact (al : Listing A) (a : A) {rows : List Column}
    {B : Test J A (Fin n)} (h : Realizes al r rows B) (q : Fin n) (g : Graph) :
    evaluate (alphabet al) (letterId al a) r (n,J.lo,J.width,q.val,rows) g = true ↔
      Accept B q (unfoldGraph al a g) := by
  rw [finite_iff]
  let z : Raw × Graph := ((n,J.lo,J.width,q.val,rows),g)
  let e := @cellId g n
  have mem : ∀ c, c ∈ cells z ↔ ∃ y, e y = c := by
    rintro ⟨i,j⟩
    simp only [cells,z,mem_cross,List.mem_range]
    exact ⟨fun t => ⟨(⟨i,t.1⟩,⟨j,t.2⟩),rfl⟩,
      by rintro ⟨y,hc⟩; obtain ⟨rfl,rfl⟩ := Prod.mk.inj hc; exact ⟨y.1.isLt,y.2.isLt⟩⟩
  have inj : Function.Injective e := by
    rintro ⟨i,j⟩ ⟨k,m⟩ p
    exact Prod.ext (Fin.ext (Prod.mk.inj p).1) (Fin.ext (Prod.mk.inj p).2)
  unfold evaluate solve
  apply answers_correct (b := step (alphabet al) (letterId al a) r z)
    mem inj (finite_cap B g (label al a g)) [] (x := (firstWorld g,q))
  rintro ⟨i,j⟩ w _
  let P := fun u : Key => (w[J.lo + u.2.2]?.getD []).contains
    (nextId g i.val u.1,u.2.1) = true
  change _ ↔ B.delta j (label al a g i) (fun u => P (key u))
  rw [h j _ P]
  simp only [step,z,List.append_nil,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,e,cellId,decide_eq_true_eq,label_id]
  rfl

theorem letter_inj (al : Listing A) : Function.Injective (letterId al) := by
  intro a b h
  have eq : stateNumber al a = stateNumber al b := Fin.ext h
  exact (state_number al a).symm.trans ((congrArg al.states.get eq).trans (state_number al b))

def equalId (x y : ℕ) := decide (x = y)

theorem equal_rec : Primrec₂ equalId := Primrec.eq.decide

end Effective
end Index
