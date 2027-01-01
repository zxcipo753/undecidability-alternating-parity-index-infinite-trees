module
public import Index.ReadDisplay
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Effective Compile
set_option maxHeartbeats 800000
variable {J : Band} {A Q X : Type} {D : Board J → Prop}

abbrev ShapeTerm (J : Band) := Term J (fun _ : Board J => True)

def shapeTerm : Term J D → ShapeTerm J
  | .leaf x => .leaf ⟨x.val,trivial⟩
  | .neg v => .neg (shapeTerm v)
  | .call b g f => .call b g (fun u => shapeTerm (f u))

theorem shape_render (v : Term J D) :
    render (tags J) (shapeTerm v) = render (tags J) v := by
  induction v with
  | leaf => rfl
  | neg _ ih => rw [shapeTerm,render,ih,render]
  | call _ _ _ ih => simp only [shapeTerm,render,ih]

variable [Listable Q] [Listable A]
inductive ReadsShape : ShapeTerm J → Expression (up J) Q A → Prop where
  | leaf {x d} (r : WordView x.val d) : ReadsShape (.leaf x) (.leaf d)
  | neg {v a} (r : ReadsShape v a) : ReadsShape (.neg v) (.neg a)
  | call {b g f a} (r : ∀ u, ReadsShape (f u) (a u)) :
      ReadsShape (.call b g f) (.call b g a)

def ReadsBoard (t : Board J) (a : Expression (up J) Q A) :=
  ∃ v : ShapeTerm J, render (tags J) v = t ∧ ReadsShape v a

theorem read_render (v : Term J D) (a : Expression (up J) Q A) :
    ReadsBoard (render (tags J) v) a ↔ ReadsShape (shapeTerm v) a := by
  refine ⟨?_,fun r => ⟨_,shape_render v,r⟩⟩
  rintro ⟨w,h,r⟩
  obtain rfl : w = shapeTerm v := decoded_term (h.trans (shape_render v).symm)
  exact r

theorem shape_unique {v : ShapeTerm J} {a b : Expression (up J) Q A}
    (r : ReadsShape v a) (s : ReadsShape v b) : a = b := by
  induction r generalizing b with
  | leaf h => cases s with | leaf k => rw [view_unique h k]
  | neg _ ih => cases s with | neg k => rw [ih k]
  | call _ ih => cases s with | call k => rw [funext (fun u => ih u (k u))]

theorem read_unique {t : Board J} {a b : Expression (up J) Q A}
    (r : ReadsBoard t a) (s : ReadsBoard t b) : a = b := by
  obtain ⟨v,rfl,h⟩ := r
  obtain ⟨w,k,y⟩ := s
  obtain rfl : w = v := decoded_term k
  exact shape_unique h y

variable {M : MachineRule Q A}

theorem read_prescribed {t : Board J} (h : Compile.prescribed J M t) :
    ∃ a : Expression (up J) Q A, ReadsBoard t a ∧ AllLeaves Enlarged a := by
  obtain ⟨v,rfl⟩ := h
  simp only [read_render]
  induction v with
  | leaf x =>
    obtain ⟨d,r,w⟩ := enlarged_view x.property
    exact ⟨_,.leaf r,w⟩
  | neg _ ih =>
    obtain ⟨a,r,w⟩ := ih
    exact ⟨_,.neg r,w⟩
  | call b g f ih =>
    choose a r w using ih
    exact ⟨_,.call r,w⟩

theorem original_values (init : Config Q A) (bound : ℕ)
    (v : Term J (Compile.Domain J M)) (a : Expression (up J) Q A)
    (r : ReadsShape (shapeTerm v) a) :
    AllLeaves (Original M) a ∧ ∀ i, Possible (legalBit (Beginnings init bound)) a i →
      Values (SeedPos J init bound) (Compile.Negatives J M) v i := by
  induction v generalizing a with
  | leaf x =>
    rw [shapeTerm] at r
    cases r with
    | leaf h =>
      exact ⟨original_view h x.property,fun i e =>
        ⟨fun p => e.1 (shown_view h p),fun p => e.2 (shown_view h p)⟩⟩
  | neg _ ih =>
    rw [shapeTerm] at r
    cases r with
    | neg h => exact ⟨(ih _ h).1,fun i => (ih _ h).2 (!i)⟩
  | call b g f ih =>
    rw [shapeTerm] at r
    cases r with
    | call h =>
      refine ⟨fun u => (ih u _ (h u)).1,?_⟩
      rintro i ⟨d,p,z⟩
      exact ⟨d,fun u => (ih u _ (h u)).2 _ (p u),z⟩

def RawSign (J : Band) (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) :=
  Sign (Compile.Domain J M) (SeedPos J init bound) (Compile.Negatives J M)

theorem read_sign {init : Config Q A} {bound : ℕ} {t : Board J} {i : Bool}
    (h : RawSign J M init bound i t) {a : Expression (up J) Q A} (r : ReadsBoard t a) :
    AllLeaves (Original M) a ∧ ∀ j, Possible (legalBit (Beginnings init bound)) a j → j = i := by
  obtain ⟨v,k,rfl⟩ := h
  obtain ⟨u,f⟩ := original_values init bound v a ((read_render v a).mp r)
  exact ⟨u,fun j y => k j (f j y)⟩

end SerialProof
end Index
