module
public import Index.LowMonitors
@[expose] public section
namespace Index
namespace Cost
open Mark
open scoped Classical
variable {G J : Band} {Q A I : Type} {f : Tree Mark}

def FlagOrder (B : Test J (Decor G) Q) :=
  ∀ q k m i P, Lower m → B.delta q ((false,k),m) P → B.delta q ((false,k),force i) P

def takeLower (B : Test J (Decor G) Q) : Test J (Letter G) Q where
  delta q a P := if a.1 then B.delta q (a,free) P
    else B.delta q (a,free) P ∨ B.delta q (a,stop) P
  mono q a P S e := by
    split
    · exact B.mono _ _ _ _ e
    · exact Or.imp (B.mono _ _ _ _ e) (B.mono _ _ _ _ e)

theorem includes_lower (B : Test J (Decor G) Q) (q : Q) (g : Board G)
    (l : ∀ u, Lower (f u)) :
    Accept B q (decorate g f) → Accept (takeLower B) q g := by
  apply increasing
  rintro ⟨u,r⟩ P
  simp only [run,takeLower,decorate]
  split
  · exact id
  · rcases l u with e|e <;> rw [e]
    · exact Or.inl
    · exact Or.inr

theorem below_upper {B : Test J (Decor G) Q} (pos : FlagOrder B)
    (q : Q) (g : Board G) (i : Tree Bool) :
    Accept (takeLower B) q g → Accept B q (decorate g (fun u => force (i u))) := by
  apply increasing
  rintro ⟨u,r⟩ P
  simp only [run,takeLower,decorate]
  cases g u with
  | mk a k =>
    cases a
    · exact Or.rec (pos r k free (i u) _ (Or.inl rfl)) (pos r k stop (i u) _ (Or.inr rfl))
    · exact id

def Predicts (B : Test J (Decor G) Q) (q : Q) :=
  ∀ g f, Accept B q (decorate g f) ↔ F g f

theorem prediction_exclusion (G : Band) :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (B : Test (up G) (Decor G) Q) (q : Q),
      FlagOrder B ∧ Predicts B q := by
  rintro ⟨Q,fin,B,q,pos,exactB⟩
  apply shift_exclusion G
  refine ⟨Q,fin,takeLower B,q,fun g => ⟨?_,?_⟩⟩
  · intro h
    by_contra z
    obtain ⟨i,r⟩ := upper_witness z
    exact r ((exactB g _).mp (below_upper pos q g i h))
  · intro h
    obtain ⟨f,l,r⟩ := lower_witness h
    exact includes_lower B q g l ((exactB _ _).mpr r)

theorem ordered_triple [Fintype I] (R : A → A → Prop) {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    (sub : ∀ i x, V i x → U x) (test : OrderedLanguage R J U) (no : ¬ ∃ Y, (∀ i, OrderedLanguage R J (Y i)) ∧ Covers U V Y)
    (w : I → Tree A → Prop) (hw : ∀ i, OrderedLanguage R J (w i)) :
    ∃ u, U u ∧ ∀ i, ∃ t, V i t ∧ ∀ j, w j u → w j t := by
  by_contra bad
  let F : Bool → Positive I := fun i => {
    fn := fun P => ∀ t, V (!i) t → ¬ ∀ j, P j → w j t
    mono := fun _ _ m e t l r => e t l (fun j h => r j (m j h)) }
  let Y := fun i x => U x ∧ (F i).fn (fun j => w j x)
  apply no
  refine ⟨Y,fun i => ordered_and test (ordered_combine hw (F i)),?_⟩
  apply (swapped _ _ _ sub).mpr
  constructor
  · intro x
    constructor
    · intro u
      by_contra n
      apply bad
      refine ⟨x,u,fun i => ?_⟩
      by_contra l
      exact n ⟨i,u,fun t e m => l ⟨t,by simpa using e,m⟩⟩
    · exact fun ⟨_,e⟩ => e.1
  · intro i x v y
    exact y.2 x (by simpa using v) (fun _ => id)

-- A structural letter is fixed by the one-hot track, while tests
-- may query any subset of the independent slots positively.
def bitInclusion {X : Type} (x y : A × (X → Prop)) :=
  x.1 = y.1 ∧ ∀ r, x.2 r → y.2 r

theorem subset_simulation {X : Type} {B : Test J (A × (X → Prop)) Q}
    (h : OrderedTest bitInclusion B) (q : Q) (a : A) (S : X → Prop) (P : Atom J Q → Prop) :
    (∃ T, B.delta q (a,T) P ∧ ∀ r, T r → S r) ↔ B.delta q (a,S) P :=
  ⟨fun ⟨T,v,s⟩ => h q (a,T) (a,S) ⟨rfl,s⟩ P v,fun v => ⟨S,v,fun _ => id⟩⟩

end Cost
end Index
