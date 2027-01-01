module
public import Index.Markers
@[expose] public section
namespace Index
open Mark
variable {J : Band} {A D Q : Type}

def ordinary : Value → Mark
  | .letter m => m
  | _ => free

def skeleton (t : Board J) : Board (up J) := fun u => t (slot u)

def total (read : Board J → Value) (t : Board J) :=
  let g := skeleton t
  let v := fun u => read (subtree t (true::slot u))
  (∀ u, (g u).1 = false → v u ≠ .bottom) ∧
    ((∃ u, (g u).1 = false ∧ v u = .top) ∨ F g (fun u => ordinary (v u)))

def attach (s : Mark → Board J) : Layout (Decor (up J)) (Letter J) :=
  ⟨fun a => a.1,fun _ => pad J,fun a => s a.2⟩

theorem normal_total {s : Mark → Board J} {read : Board J → Value}
    (h : ∀ m, read (s m) = .letter m) (g : Board (up J)) (f : Tree Mark) :
    total read (encode (attach s) (decorate g f)) ↔ F g f := by
  have head : skeleton (encode (attach s) (decorate g f)) = g :=
    funext (fun u => encode_head _ _ _)
  let f' := fun u => if (g u).1 then free else f u
  have sides : ∀ u, read (subtree (encode (attach s) (decorate g f)) (true::slot u)) =
      .letter (f' u) := by
    intro u
    rw [encode_side]
    exact h _
  have e : F g f' ↔ F g f := by
    constructor <;> apply raises_game <;> intro u l <;> simp [f',l,Raises]
  simp only [total,head,sides,ordinary,e]
  simp

theorem collapse_order {B : Machine J Q} {s : Mark → Board J}
    (le : ∀ m, Lower m → ∀ i q, Accept B q (s m) → Accept B q (s (force i))) :
    PositiveOrder (collapse B (attach s)) := by
  intro q k m i P lower
  exact collapse_mono B (attach s) ((false,k),m) ((false,k),force i) rfl rfl (le m lower i) q P

-- The full extraction direction, for every supplied certificate system.
-- All side observations are taken only after the hypothetical test is fixed.
theorem extract_cover [Fintype A] [Fintype D] {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    (C : Certificates A D V) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) (test : Recognizes J U)
    (yes : Recognizes J (total (J := J) (decoder U C))) : Feasible J U V := by
  classical
  by_contra no
  obtain ⟨Q,fin,B,q,eq⟩ := yes
  obtain ⟨s,dec,le⟩ := four_sides (I := Unit) (S := fun _ => Q)
    C sub dis test no (fun _ => B)
  apply (positive J).2
  refine ⟨Q,fin,collapse B (attach s),q,collapse_order (fun m l i => le m l i ()),?_⟩
  intro g f
  rw [collapse_exact,eq,normal_total dec]



-- One letter records the active states and an allowed set of coloured
-- continuations at each state. Inactive rows are irrelevant.
abbrev Advice (K : Band) (Q : Type) := Q → Prop × (Atom K Q → Prop)

variable {K : Band}

def Enabled (w : Tree (Advice K Q)) (x : Pos Q) := (w x.1 x.2).1

def Follow (w : Tree (Advice K Q)) (x : Pos Q) (k : ℕ) (y : Pos Q) :=
  Enabled w x ∧ ∃ z : Atom K Q, (w x.1 x.2).2 z ∧ k = color K z.2.2 ∧ y = (z.1::x.1,z.2.1)

def Verified (B : Test K A Q) (q : Q) (t : Tree A) (w : Tree (Advice K Q)) :=
  Enabled w ([],q) ∧
  (∀ x, Enabled w x → B.delta x.2 (t x.1) (w x.1 x.2).2) ∧
  (∀ x k y, Follow w x k y → Enabled w y) ∧
  ∀ (p : ℕ → Pos Q) c, (∀ i, Follow w (p i) (c i) (p (i+1))) → Good true c

theorem advice_exact (B : Test K A Q) (q : Q) (t : Tree A) :
    Accept B q t ↔ ∃ w, Verified B q t w := by
  constructor
  · rintro ⟨R,h⟩
    let w : Tree (Advice K Q) := fun u r => (R.dom (u,r),exits K u (R.edge (u,r)))
    have e : ∀ x k y, Follow w x k y → R.edge x k y := by
      rintro x _ _ ⟨_,z,a,rfl,rfl⟩
      exact a
    exact ⟨w,h,fun x m => R.play x m,fun _ _ _ v => R.stay _ _ _ (e _ _ _ v),
      fun p c path => R.parity p c (fun i => e _ _ _ (path i))⟩
  · rintro ⟨w,h,l,s,p⟩
    refine ⟨⟨Enabled w,Follow w,?_,s,p⟩,h⟩
    intro x a
    exact B.mono _ _ _ _ (fun z e => ⟨a,z,e,rfl,rfl⟩) (l x a)

abbrev Tape (A : Type) (K : Bool → Band) (S : Bool → Type) :=
  A × ((i : Bool) → Advice (K i) (S i))

def certify {V : Bool → Tree A → Prop} (K : Bool → Band) {S : Bool → Type}
    (B : ∀ i, Test (K i) A (S i)) (q : ∀ i, S i)
    (ok : ∀ i t, Accept (B i) (q i) t ↔ V i t) :
    Certificates A (Tape A K S) V where
  letter _ := Prod.fst
  correct i t := Verified (B i) (q i) (Prod.fst ∘ t) (fun u => (t u).2 i)
  sound i _ h := (ok i _).mp ((advice_exact _ _ _).mpr ⟨_,h⟩)
  complete i t h := by
    obtain ⟨w,p⟩ := (advice_exact _ _ _).mp ((ok i t).mpr h)
    let z : ∀ j, Tree (Advice (K j) (S j)) := fun j =>
      if e : i = j then e ▸ w else fun _ _ => (False,fun _ => False)
    have same : z i = w := by simp [z]
    refine ⟨fun u => (t u,fun j => z j u),?_,rfl⟩
    change Verified _ _ t (z i)
    rwa [same]

def Regular (L : Tree A → Prop) := ∃ K, Recognizes K L

theorem finite_certificates [Fintype A] {V : Bool → Tree A → Prop}
    (reg : ∀ i, Regular (V i)) :
    ∃ (D : Type) (_ : Fintype D), Nonempty (Certificates A D V) := by
  classical
  unfold Regular Recognizes at reg
  choose K S fin B q ok using reg
  exact ⟨Tape A K S,inferInstance,⟨certify K B q ok⟩⟩

theorem total_obstruction [Fintype A] {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    (reg : ∀ i, Regular (V i)) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) (test : Recognizes J U) (no : ¬ Feasible J U V) :
    ∃ (D : Type) (_ : Fintype D) (C : Certificates A D V),
      ¬ Recognizes J (total (J := J) (decoder U C)) := by
  obtain ⟨D,fin,⟨C⟩⟩ := finite_certificates reg
  exact ⟨D,fin,C,fun h => no (extract_cover C sub dis test h)⟩

end Index
