module
public import Index.Interconvert
@[expose] public section
namespace Index
namespace Effective

variable {A C H Q : Type} {K : Band}

structure Front (K : Band) (A C H : Type) where
  delta : C → A → (Atom K (C ⊕ H) → Prop) → Prop
  mono : ∀ c a P U, (∀ z, P z → U z) → delta c a P → delta c a U

def linked (D : Front K A C H) (B : Test K A Q) (f : C → Q) (j : H → Q) :=
  ∀ c a P, B.delta (f c) a P ↔ D.delta c a
    (fun z => P (z.1,Sum.elim f j z.2.1,z.2.2))

def reroot (g : Graph) (i : ℕ) : Graph := (g.1,i,g.2.2)

def frontGame (al : Listing A) (a : A) (D : Front K A C H)
    (L : H → Tree A → Prop) (g : Graph) : Arena (World g × C) where
  step s P := D.delta s.2 (label al a g s.1) (fun z =>
    let v := nextWorld g s.1 z.1
    Sum.elim (fun c => P (color K z.2.2) (v,c))
      (fun b => L b (unfoldGraph al a (reroot g v.val))) z.2.1)
  mono _ _ _ h := D.mono _ _ _ _ (by
    rintro ⟨d,c|b,k⟩
    · exact h _ _
    · exact id)

theorem front_cap (al : Listing A) (a : A) (D : Front K A C H)
    (L : H → Tree A → Prop) (g : Graph) : Bounded (frontGame al a D L g) (K.lo+K.width) :=
  fun _ _ _ h => D.mono _ _ _ _ (by
    rintro ⟨d,c|b,k⟩
    · exact h _ (Nat.add_lt_add_left k.isLt _) _
    · exact id)

theorem reroot_exact (al : Listing A) (a : A) (B : Test K A Q) (g : Graph)
    (i : World g) (q : Q) :
    Accept B q (unfoldGraph al a (reroot g i.val)) ↔
      Win (finiteRun B g (label al a g)) true (i,q) := by
  rw [finite_iff]
  have eq : firstWorld (reroot g i.val) = i := bounded_index _ i
  rw [eq]
  rfl

theorem front_win (al : Listing A) (a : A) {D : Front K A C H}
    {B : Test K A Q} {f : C → Q} {j : H → Q} {L : H → Tree A → Prop}
    (h : linked D B f j) (spec : ∀ b t, Accept B (j b) t ↔ L b t)
    (g : Graph) (c : C) (b : Bool) :
    Win (finiteRun B g (label al a g)) b (firstWorld g,f c) →
      Win (frontGame al a D L g) b (firstWorld g,c) := by
  rintro ⟨R,r⟩
  let m := fun z : World g × C => (z.1,f z.2)
  refine ⟨⟨fun z => R.dom (m z),fun z k w => R.edge (m z) k (m w),?_,
    fun _ _ _ => R.stay _ _ _,fun p => R.parity (m ∘ p)⟩,r⟩
  rintro ⟨i,u⟩ s
  have p := R.play _ s
  cases b
  · intro w
    apply p
    apply (h u _ _).mpr
    apply D.mono _ _ _ _ _ w
    rintro ⟨d,t|t,k⟩
    · exact id
    · intro yes e
      exact excludes ((reroot_exact al a B g (nextWorld g i d) (j t)).mp
        ((spec t _).mpr yes)) ⟨R,R.stay _ _ _ e⟩
  · apply D.mono _ _ _ _ _ ((h u _ _).mp p)
    rintro ⟨d,t|t,k⟩
    · exact id
    · intro e
      exact (spec t _).mp ((reroot_exact al a B g (nextWorld g i d) (j t)).mpr
        ⟨R,R.stay _ _ _ e⟩)

theorem front_exact (al : Listing A) (a : A) {D : Front K A C H}
    {B : Test K A Q} {f : C → Q} {j : H → Q} {L : H → Tree A → Prop}
    (h : linked D B f j) (spec : ∀ b t, Accept B (j b) t ↔ L b t)
    (g : Graph) (c : C) :
    Accept B (f c) (unfoldGraph al a g) ↔ Win (frontGame al a D L g) true (firstWorld g,c) := by
  rw [finite_iff]
  exact ⟨front_win al a h spec g c true,fun w =>
    (determined (finite_cap _ _ _) _).resolve_right
      (fun v => excludes w (front_win al a h spec g c false v))⟩

end Effective
end Index
