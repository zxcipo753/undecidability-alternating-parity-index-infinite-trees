module
public import Index.FrameBinders
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {D V I : Type} {R : A → A → Prop} {r : V → Color J}

def many (b : Bool) (f : I → Mu J D A V) : List I → Mu J D A V
  | [] => .atom (fun _ => !b)
  | i::l => if b then .disj (f i) (many b f l) else .conj (f i) (many b f l)

theorem many_ready (b : Bool) (f : I → Mu J D A V) (l : List I)
    (h : ∀ i, Ready r R (f i)) : Ready r R (many b f l) := by
  induction l with
  | nil => exact ⟨trivial,fun _ _ _ => id⟩
  | cons i l ih =>
    cases b <;> exact ⟨⟨(h i).1,ih.1⟩,(h i).2,ih.2⟩

theorem many_some (M : Frame D A X) (v : Valuation V X) (x : X)
    (f : I → Mu J D A V) (l : List I) :
    interp M (many true f l) v x ↔ ∃ i ∈ l, interp M (f i) v x := by
  induction l with
  | nil => simp [many,interp]
  | cons i l ih =>
    change (interp M (f i) v x ∨ interp M (many true f l) v x) ↔ _
    simp [ih]

theorem many_all (M : Frame D A X) (v : Valuation V X) (x : X)
    (f : I → Mu J D A V) (l : List I) :
    interp M (many false f l) v x ↔ ∀ i ∈ l, interp M (f i) v x := by
  induction l with
  | nil => simp [many,interp]
  | cons i l ih =>
    change (interp M (f i) v x ∧ interp M (many false f l) v x) ↔ _
    simp [ih]

noncomputable def positiveDNF [Fintype I] (f : I → Mu J D A V) (P : (I → Prop) → Prop) :=
  many true (fun s : I → Prop => many false f (Finset.univ.filter s).toList)
    (Finset.univ.filter P).toList

theorem dnf_ready [Fintype I] (f : I → Mu J D A V) (P : (I → Prop) → Prop)
    (h : ∀ i, Ready r R (f i)) : Ready r R (positiveDNF f P) :=
  many_ready _ _ _ (fun _ => many_ready _ _ _ h)

theorem dnf_exact [Fintype I] (M : Frame D A X) (v : Valuation V X) (x : X)
    (f : I → Mu J D A V) (P : (I → Prop) → Prop)
    (m : ∀ s t, (∀ i, s i → t i) → P s → P t) :
    interp M (positiveDNF f P) v x ↔ P (fun i => interp M (f i) v x) := by
  simp only [positiveDNF,many_some,many_all,Finset.mem_toList,Finset.mem_filter,
    Finset.mem_univ,true_and]
  exact ⟨fun ⟨s,h,u⟩ => m _ _ u h,fun h => ⟨_,h,fun _ => id⟩⟩

def runScheme (B : Scheme J D A Q) (M : Frame D A X) : Arena (X × Q) where
  step z P := B.step M z.1 z.2 (fun a y => P (color J a.1) (y,a.2))
  mono _ _ _ m := B.mono _ _ _ _ _ (fun _ _ => m _ _)

theorem ranked_scheme [Fintype Q] (B : Scheme J D A Q) (h : Printable B R) (q : Q) :
    ∃ p : Mu J D A Empty, Ready Empty.elim R p ∧ ∀ (X : Type) (M : Frame D A X) x,
      interp M p Empty.elim x ↔ Win (runScheme B M) true (x,q) := by
  obtain ⟨F,n,w⟩ := solve_scheme B R h Finset.univ Empty.elim (fun _ => .atom (fun _ => false))
    (fun _ => ⟨trivial,fun _ _ _ => id⟩) (fun _ _ v => v.elim)
  refine ⟨F q,n q,fun X M x => ?_⟩
  rw [w]
  simp only [running,Finset.mem_univ,ite_true]
  rfl

def fromMixed (B : Test J A Q) (b : Mode J Q) : Scheme J Bool A Q where
  step M x q P := B.delta q (M.label x) fun z =>
    realize (b z) M.edge z.1 x (P (z.2.2,z.2.1))
  mono _ _ _ _ _ m := B.mono _ _ _ _ (fun _ => realize_mono (fun _ _ => m _ _))

def modalExit (b : Mode J Q) (H : Port J Q → Mu J Bool A V) (z : Atom J Q) :=
  let p := H (z.2.2,z.2.1)
  if b z then p.dia z.1 else p.box z.1

theorem exit_meaning (b : Mode J Q) (H : Port J Q → Mu J Bool A V)
    (M : Frame Bool A X) (v : Valuation V X) (x : X) (z : Atom J Q) :
    interp M (modalExit b H z) v x ↔
      realize (b z) M.edge z.1 x (interp M (H (z.2.2,z.2.1)) v) := by
  cases k : b z <;> simp only [modalExit,k,realize,ite_true,ite_false,Bool.false_eq_true] <;> rfl

theorem mixed_printable [Fintype Q] [Fintype A] (B : Test J A Q) (b : Mode J Q)
    (refl : ∀ x, R x x) (trans : ∀ x y z, R x y → R y z → R x z)
    (inc : OrderedTest R B) : Printable (fromMixed B b) R := by
  intro V r H n
  let g := fun q a => positiveDNF (modalExit b H) (B.delta q a)
  let f := fun q a => Mu.conj (.atom (fun t => decide (R a t))) (g q a)
  refine ⟨fun q => many true (f q) Finset.univ.toList,?_,?_⟩
  · intro q
    apply many_ready
    intro a
    have w : Ready r R (g q a) := by
      apply dnf_ready
      intro z
      unfold modalExit
      dsimp only
      split <;> exact n _
    exact ⟨⟨trivial,w.1⟩,fun u v e t => decide_eq_true (trans a u v (of_decide_eq_true t) e),w.2⟩
  · intro X M v x q
    have eq (a : A) : interp M (f q a) v x ↔ R a (M.label x) ∧
        B.delta q a (fun z => realize (b z) M.edge z.1 x (interp M (H (z.2.2,z.2.1)) v)) := by
      change (decide (R a (M.label x)) = true ∧ interp M (g q a) v x) ↔ _
      simp only [g,dnf_exact M v x _ _ (B.mono q a),decide_eq_true_eq,exit_meaning]
    simp only [many_some,Finset.mem_toList,Finset.mem_univ,true_and,eq]
    exact ⟨fun ⟨a,r,t⟩ => inc q _ _ r _ t,fun t => ⟨_,refl _,t⟩⟩

theorem mixed_formula [Fintype Q] [Fintype A] (B : Test J A Q) (q : Q) (b : Mode J Q)
    (refl : ∀ x, R x x) (trans : ∀ x y z, R x y → R y z → R x z)
    (inc : OrderedTest R B) :
    ∃ p : Mu J Bool A Empty, p.ranked Empty.elim ∧ p.positive R ∧
      ∀ (X : Type) (M : Frame Bool A X) x,
        interp M p Empty.elim x ↔ Win (mixed M.edge M.label B b) true (x,q) := by
  obtain ⟨p,n,w⟩ := ranked_scheme _ (mixed_printable B b refl trans inc) q
  exact ⟨p,n.1,n.2,w⟩

theorem unrestricted_formula [Fintype Q] [Fintype A] (B : Test J A Q) (q : Q) (b : Mode J Q) :
    ∃ p : Mu J Bool A Empty, p.ranked Empty.elim ∧
      ∀ (X : Type) (M : Frame Bool A X) x,
        interp M p Empty.elim x ↔ Win (mixed M.edge M.label B b) true (x,q) := by
  obtain ⟨p,n,_,w⟩ := mixed_formula B q b (R := Eq) (fun _ => rfl)
    (fun _ _ _ => Eq.trans) (by rintro _ _ _ rfl _; exact id)
  exact ⟨p,n,w⟩

theorem scan_formula [Fintype A] {b : Bool} {P : Display A → Prop} (h : Tested J b P) :
    ∃ p : Mu J Bool (Block A) Empty, p.ranked Empty.elim ∧ p.positive blockOrder ∧
      ∀ (X : Type) (M : Frame Bool (Block A) X) x,
        interp M p Empty.elim x ↔ Pass b M.edge M.label P x := by
  obtain ⟨Y,f,B,q,o,w⟩ := h
  have refl : ∀ x : Block A, blockOrder x x := by
    rintro (_|a)
    · trivial
    · exact fun _ => id
  have tr : ∀ x y z : Block A, blockOrder x y → blockOrder y z → blockOrder x z := by
    rintro (_|a) (_|b) (_|c) <;> simp only [blockOrder] <;> tauto
  obtain ⟨p,n,d,t⟩ := mixed_formula B q (fun _ => b) refl tr o
  exact ⟨p,n,d,fun X M x => (t X M x).trans (w X M.edge M.label x)⟩

end SerialProof
end Index
