module
public import Index.Balance
@[expose] public section
namespace Index
namespace Cost
variable {Q A X : Type}

abbrev Display (X : Type) := List (Sym X → Prop)

def principal (z : List (Sym X)) : Display X :=
  z.map (fun a b => orderSym b a)

def Grows (d e : Display X) := List.Forall₂ (fun S T => ∀ a, S a → T a) d e

def SupportsLower (x : List X) (d : Display X) :=
  ∃ i : Bool, List.Forall₂ (fun a S => S (.inl (i,a))) x d

theorem lower_check (a : X) (i : Bool) (S : Sym X → Prop) :
    S (.inl (i,a)) ↔ ∀ b, orderSym b (.inl (i,a)) → S b := by
  constructor
  · rintro h b (rfl|⟨_,_,e,_⟩)
    · exact h
    · contradiction
  · exact fun h => h _ (.inl rfl)

theorem support_principal (x : List X) (z : List (Sym X)) :
    SupportsLower x (principal z) ↔ BelowWord x z := by
  apply exists_congr
  intro i
  induction z generalizing x with
  | nil => simp [principal]
  | cons a z ih =>
    simp only [principal,List.map_cons,List.forall₂_cons_right_iff] at *
    simp only [ih,ExtendsTag]

theorem support_grows {d e : Display X} {x : List X} (m : Grows d e)
    (h : SupportsLower x d) : SupportsLower x e := by
  obtain ⟨i,p⟩ := h
  refine ⟨i,?_⟩
  induction m generalizing x with
  | nil => exact p
  | cons l _ ih =>
    obtain ⟨a,t,u,v,rfl⟩ := List.forall₂_cons_right_iff.mp p
    exact .cons (l _ u) (ih v)

abbrev Word (Q A : Type) := Display (Glyph Q A)
def Original (M : MachineRule Q A) (d : Word Q A) :=
  ∃ z, Legal Vertex (Edge M) z ∧ d = principal z
def Enlarged (d : Word Q A) := ∃ x, Vertex x ∧ SupportsLower x d
def Shows (P : Text Q A → Prop) (d : Word Q A) :=
  ∃ i x, P x ∧ d = principal (tagWord i x)

def bit (P : Text Q A → Prop) (d : Word Q A) (b : Bool) :=
  ∃ x, Vertex x ∧ SupportsLower x d ∧ (P x ↔ b = true)

theorem bit_grows {P : Text Q A → Prop} {d e : Word Q A} {b : Bool}
    (m : Grows d e) (h : bit P d b) : bit P e b := by
  obtain ⟨x,v,s,p⟩ := h
  exact ⟨x,v,support_grows m s,p⟩

theorem bit_exists (P : Text Q A → Prop) {d : Word Q A} (h : Enlarged d) :
    ∃ b, bit P d b := by
  classical
  obtain ⟨x,v,s⟩ := h
  exact ⟨decide (P x),x,v,s,decide_eq_true_iff.symm⟩

theorem original_support {M : MachineRule Q A} {P : Text Q A → Prop}
    (h : Invariant Vertex (Starts M) Errors (Edge M) P)
    {d : Word Q A} (o : Original M d) :
    ∃ x, Vertex x ∧ SupportsLower x d ∧ ∀ y, SupportsLower y d → (P y ↔ P x) := by
  rcases o with ⟨_,⟨i,x,v,rfl⟩|⟨x,y,v,w,e,rfl⟩,rfl⟩
  · simp only [support_principal,below_tag]
    exact ⟨x,v,rfl,fun _ e => e ▸ Iff.rfl⟩
  · have l : x.length = y.length := e.elim (congrArg List.length) (edge_length M x y)
    have eq : P x ↔ P y := e.elim (fun u => u ▸ Iff.rfl) (h.2.2 x y v w)
    simp only [support_principal,below_edge _ _ _ l]
    refine ⟨x,v,Or.inl rfl,?_⟩
    rintro _ (rfl|rfl)
    · exact Iff.rfl
    · exact eq.symm

theorem bit_agreement {M : MachineRule Q A} {P : Text Q A → Prop}
    (h : Invariant Vertex (Starts M) Errors (Edge M) P)
    {d : Word Q A} (o : Original M d) {b c : Bool} (u : bit P d b) (v : bit P d c) : b = c := by
  obtain ⟨_,_,_,e⟩ := original_support h o
  obtain ⟨x,_,s,p⟩ := u
  obtain ⟨y,_,t,q⟩ := v
  have z := p.symm.trans ((e x s).trans ((e y t).symm.trans q))
  cases b <;> cases c <;> simp_all only [Bool.false_eq_true,iff_true,iff_false,not_true_eq_false]

theorem bit_allowed {M : MachineRule Q A} {P : Text Q A → Prop}
    (h : Invariant Vertex (Starts M) Errors (Edge M) P)
    {d : Word Q A} {b : Bool} (u : bit P d b) :
    (Shows (Starts M) d → b = true) ∧ (Shows Errors d → b = false) := by
  obtain ⟨x,_,s,p⟩ := u
  constructor
  · rintro ⟨i,y,l,rfl⟩
    obtain rfl := (below_tag i x y).mp ((support_principal _ _).mp s)
    exact p.mp (h.1 _ l)
  · rintro ⟨i,y,l,rfl⟩
    obtain rfl := (below_tag i x y).mp ((support_principal _ _).mp s)
    cases b
    · rfl
    · exact False.elim (h.2.1 _ l (p.mpr rfl))

end Cost
end Index
