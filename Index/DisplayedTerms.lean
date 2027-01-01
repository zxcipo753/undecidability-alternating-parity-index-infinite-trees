module
public import Index.DisplayedWords
public import Index.Terms
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
variable {Q A : Type} {G : Band}

-- The marking game itself has the large interval G. Structural data
-- agree at every comparison, including the owner, priority and sign.
inductive Expression (G : Band) (Q A : Type) where
  | leaf (d : Word Q A)
  | neg (x : Expression G Q A)
  | call (a : Bool) (g : Board G) (f : Tree (Expression G Q A))

def AllLeaves (P : Word Q A → Prop) : Expression G Q A → Prop
  | .leaf d => P d
  | .neg x => AllLeaves P x
  | .call _ _ f => ∀ u, AllLeaves P (f u)

inductive Raises : Expression G Q A → Expression G Q A → Prop where
  | leaf {d e} (h : Grows d e) : Raises (.leaf d) (.leaf e)
  | neg {x y} (h : Raises x y) : Raises (.neg x) (.neg y)
  | call {a g f k} (h : ∀ u, Raises (f u) (k u)) : Raises (.call a g f) (.call a g k)

def Possible (v : Word Q A → Bool → Prop) : Expression G Q A → Bool → Prop
  | .leaf d, b => v d b
  | .neg x, b => Possible v x (!b)
  | .call a g f, b => ∃ d, (∀ u, Possible v (f u) (d u)) ∧ (result a g d ↔ b = true)

def allowed (M : MachineRule Q A) (d : Word Q A) (b : Bool) :=
  (Shows (Starts M) d → b = true) ∧ (Shows Errors d → b = false)

def Forced (M : MachineRule Q A) (b : Bool) (x : Expression G Q A) :=
  AllLeaves (Original M) x ∧ ∀ i, Possible (allowed M) x i → i = b

theorem values_grow {x y : Expression G Q A} (P : Text Q A → Prop) (m : Raises x y) :
    ∀ b, Possible (bit P) x b → Possible (bit P) y b := by
  induction m with
  | leaf h => exact fun _ => bit_grows h
  | neg _ ih => exact fun b => ih (!b)
  | call _ ih =>
    rintro b ⟨d,s,z⟩
    exact ⟨d,fun u => ih u _ (s u),z⟩

theorem enlarged_values (P : Text Q A → Prop) (x : Expression G Q A) (h : AllLeaves Enlarged x) :
    ∃ b, Possible (bit P) x b := by
  induction x with
  | leaf d => exact bit_exists P h
  | neg x ih =>
    obtain ⟨i,s⟩ := ih h
    exact ⟨!i,by simpa only [Possible,Bool.not_not]⟩
  | call a g f ih =>
    choose d s using fun u => ih u (h u)
    exact ⟨decide (result a g d),d,s,decide_eq_true_iff.symm⟩

theorem original_values {M : MachineRule Q A} {P : Text Q A → Prop}
    (h : Invariant Vertex (Starts M) Errors (Edge M) P)
    (x : Expression G Q A) (o : AllLeaves (Original M) x) :
    ∃ i, Possible (allowed M) x i ∧ ∀ b, Possible (bit P) x b ↔ b = i := by
  induction x with
  | leaf d =>
    obtain ⟨y,v,s,_⟩ := original_support h o
    obtain ⟨i,w⟩ := bit_exists P (d := d) ⟨y,v,s⟩
    exact ⟨i,bit_allowed h w,fun b => ⟨fun u => bit_agreement h o u w,fun e => e.symm ▸ w⟩⟩
  | neg x ih =>
    obtain ⟨i,w,e⟩ := ih o
    refine ⟨!i,by simpa only [Possible,Bool.not_not],?_⟩
    intro b
    rw [Possible,e]
    cases i <;> cases b <;> decide
  | call a g f ih =>
    choose d s e using fun u => ih u (o u)
    refine ⟨decide (result a g d),⟨d,s,decide_eq_true_iff.symm⟩,fun b => ?_⟩
    constructor
    · rintro ⟨y,t,w⟩
      obtain rfl : y = d := funext fun u => (e u _).mp (t u)
      cases b <;> simp [w]
    · rintro rfl
      exact ⟨d,fun u => (e u _).mpr rfl,decide_eq_true_iff.symm⟩

theorem upward_cover (M : MachineRule Q A) (G : Band) :
    let U := fun x : Expression G Q A => AllLeaves Enlarged x
    let C := fun b x => U x ∧ Possible (bit balanced) x b
    (∀ x, U x ↔ ∃ b, C b x) ∧ (∀ i x y, Raises x y → C i x → C i y) ∧
      ∀ i x, Forced M i x → C i x ∧ ¬ C (!i) x := by
  intro U C
  have sub : ∀ x, AllLeaves (Original M) x → U x := by
    intro x
    induction x with
    | leaf d =>
      intro h
      obtain ⟨y,v,s,_⟩ := original_support (balanced_invariant M) h
      exact ⟨y,v,s⟩
    | neg _ ih => exact ih
    | call _ _ _ ih => exact fun h u => ih u (h u)
  have up : ∀ x y, Raises x y → U x → U y := by
    intro x y r
    induction r with
    | leaf m =>
      rintro ⟨y,v,h⟩
      exact ⟨y,v,support_grows m h⟩
    | neg _ ih => exact ih
    | call _ ih => exact fun h u => ih u (h u)
  refine ⟨fun x => ⟨?_,fun ⟨_,p,_⟩ => p⟩,fun i x y r p =>
    ⟨up _ _ r p.1,values_grow balanced r i p.2⟩,?_⟩
  · intro l
    obtain ⟨b,w⟩ := enlarged_values balanced x l
    exact ⟨b,l,w⟩
  · rintro i x ⟨o,z⟩
    obtain ⟨b,v,e⟩ := original_values (balanced_invariant M) x o
    obtain rfl := z b v
    exact ⟨⟨sub x o,(e b).mpr rfl⟩,fun p => (by cases b <;> simp : (!b) ≠ b) ((e _).mp p.2)⟩

theorem no_meet (M : MachineRule Q A) (u t₀ t₁ : Expression G Q A)
    (l : AllLeaves Enlarged u) (z : Forced M false t₀) (o : Forced M true t₁)
    (r : Raises u t₀) (s : Raises u t₁) : False := by
  obtain ⟨cov,inc,sep⟩ := upward_cover M G
  obtain ⟨b,v⟩ := (cov u).mp l
  cases b
  · exact (sep _ _ o).2 (inc _ _ _ s v)
  · exact (sep _ _ z).2 (inc _ _ _ r v)

end Cost
end Index
