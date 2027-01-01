module
public import Index.Tie
public import Index.Family
@[expose] public section
namespace Index
variable {A Q V : Type} {J : Band} {r : V → Color J}

theorem base_le (c : Color J) : base J ≤ c := Nat.zero_le _

def shiftOpen (D : OpenGame J A Q V) (q : Q) (d : Bool) : OpenGame J A (Option Q) V where
  rank x := match x with
    | none => base J
    | some i => D.rank i
  step x a e P := match x with
    | none => P (d,some q,base J)
    | some i => D.step i a e (fun z => P (z.1,some z.2.1,z.2.2))
  mono x _ _ _ _ _ m h := by
    cases x
    · exact h (d,some q,base J) (base_le _) (base_le _)
    · exact D.mono _ _ _ _ _ _ m (fun z => h (z.1,some z.2.1,z.2.2))

theorem shift_scoped {D : OpenGame J A Q V} {L : V → Prop} (ok : Scoped D r L) (q : Q)
    (d : Bool) : Scoped (shiftOpen D q d) r L := by
  intro x a p w P m
  cases x
  · exact id
  · exact ok _ _ _ _ _ m

theorem shift_semantics (D : OpenGame J A Q V) (q : Q) (d : Bool) (t : Tree A) (e : Env V)
    (u : Addr) : succeeds (shiftOpen D q d) none t e u ↔ succeeds D q t e (d::u) := by
  unfold succeeds
  rw [one_step (open_bound _ _ _)]
  let f := fun z : Pos Q => (z.1,some z.2)
  have inj : Function.Injective f := by rintro ⟨a,b⟩ ⟨k,j⟩; simp [f]
  exact embed (H := openRun (shiftOpen D q d) t e) (open_bound D t e) f inj
    (fun _ _ => Iff.rfl) (d::u,q)

variable {X : Bool → Type}

def forkOpen (D : ∀ i, OpenGame J A (X i) V) (q : ∀ i, X i) (b : Bool) :
    OpenGame J A (SumQ X) V where
  rank x := match x with
    | none => base J
    | some i => (D i.1).rank i.2
  step x a e P :=
    let runAt := fun i y => (D i).step y a e (fun z => P (z.1,some ⟨i,z.2.1⟩,z.2.2))
    match x with
    | none => chooseAt b (fun i => runAt i (q i))
    | some i => runAt i.1 i.2
  mono x _ _ _ _ _ m h := by
    cases x with
    | none =>
      apply choice_mono
      intro i
      exact (D i).mono _ _ _ _ _ _ m
        (fun z _ l => h (z.1,some ⟨i,z.2.1⟩,z.2.2) (base_le _) l)
    | some i =>
      exact (D i.1).mono _ _ _ _ _ _ m
        (fun z => h (z.1,some ⟨i.1,z.2.1⟩,z.2.2))

theorem fork_scoped {D : ∀ i, OpenGame J A (X i) V} {L : Bool → V → Prop}
    (ok : ∀ i, Scoped (D i) r (L i)) (q : ∀ i, X i) (b : Bool) :
    Scoped (forkOpen D q b) r (fun v => ∃ i, L i v) := by
  intro x a p w P m
  cases x with
  | none =>
    apply choice_mono
    exact fun i => ok i _ _ _ _ _ (fun v l _ => m v ⟨i,l⟩ (base_le _))
  | some i => exact ok i.1 _ _ _ _ _ (fun v l => m v ⟨i.1,l⟩)

theorem fork_semantics (D : ∀ i, OpenGame J A (X i) V) (q : ∀ i, X i) (b : Bool)
    (t : Tree A) (e : Env V) (u : Addr) :
    succeeds (forkOpen D q b) none t e u ↔ chooseAt b (fun i => succeeds (D i) (q i) t e u) := by
  let F := forkOpen D q b
  have localEq : ∀ i, succeeds F (some ⟨i,q i⟩) t e u ↔ succeeds (D i) (q i) t e u := by
    intro i
    let f := fun z : Pos (X i) => (z.1,(some ⟨i,z.2⟩ : SumQ X))
    have inj : Function.Injective f := by rintro ⟨a,c⟩ ⟨k,j⟩; simp [f]
    exact embed (H := openRun F t e) (open_bound (D i) t e) f inj (fun _ _ => Iff.rfl) (u,q i)
  unfold succeeds
  rw [one_step (open_bound _ _ _)]
  change chooseAt b _ ↔ chooseAt b _
  apply iff_of_eq
  apply congrArg (chooseAt b)
  funext i
  apply propext
  exact (one_step (open_bound F t e) (u,some ⟨i,q i⟩)).symm.trans (localEq i)

end Index
