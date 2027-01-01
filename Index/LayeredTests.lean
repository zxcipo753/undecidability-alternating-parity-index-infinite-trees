module
public import Index.LocalMinima
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
open Effective Effective.Uniform Compile
set_option maxHeartbeats 1800000
variable {J : Band} {A I Q V : Type} {S : I → Type}

def observe (K : I → Tree A → Prop) (t : Tree A) : Tree (Signals A I) :=
  fun u => (t u,fun i => K i (subtree t u))

def Layers (J : Band) (L : Tree A → Prop) :=
  ∃ (I : Type) (_ : Fintype I) (K : I → Tree A → Prop) (H : Tree (Signals A I) → Prop),
    (∀ i, Recognizes J (K i)) ∧ Recognizes (up J) H ∧ ∀ t, H (observe K t) ↔ L t

def liftHigh (B : Test (up J) A Q) := widen B (bump J)

theorem high_run (B : Test (up J) A Q) (t : Tree A) : run (liftHigh B) t = run B t :=
  widen_run _ _ (firstSpan J).exactColor t

def signedSide (D : Test J A Q) (b : Bool) : Test (larger J) A Q :=
  if b then widen D (keep J) else liftHigh (dualTest D)

theorem signed_accept (D : Test J A Q) (b : Bool) (r : Q) (t : Tree A) :
    Accept (signedSide D b) r t ↔ (b = true ↔ Accept D r t) := by
  cases b
  · simp only [signedSide,Bool.false_eq_true,ite_false,false_iff]
    unfold Accept
    rw [high_run]
    exact negative_exact _ _ _
  · simp only [signedSide,ite_true,true_iff]
    unfold Accept
    rw [widen_run D (keep J) (fun _ => rfl)]

abbrev LayerState (Q : Type) (S : I → Type) := Q ⊕ (Bool × Sigma S)

def pushSide (Q : Type) (S : I → Type) (i : I) (b : Bool)
    (z : Atom J (S i)) : Atom J (LayerState Q S) := (z.1,.inr (b,⟨i,z.2.1⟩),z.2.2)

def pushMain (S : I → Type) (z : Atom J Q) : Atom J (LayerState Q S) :=
  (z.1,.inl z.2.1,z.2.2)

noncomputable def attachSides (B : Test (larger J) (Signals A I) Q)
    (D : ∀ i, Test J A (S i)) (r : ∀ i, S i) : Test (larger J) A (LayerState Q S) where
  delta q a P :=
    let w := fun i b z => (signedSide (D i) b).delta z a (P ∘ pushSide Q S i b)
    match q with
    | .inr (b,⟨i,z⟩) => w i b z
    | .inl s => ∃ v : I → Prop, (∀ i, w i (decide (v i)) (r i)) ∧
        B.delta s (a,v) (P ∘ pushMain S)
  mono q a P T m := by
    rcases q with s|⟨b,i,z⟩
    · rintro ⟨v,h,g⟩
      exact ⟨v,fun i => (signedSide (D i) _).mono _ _ _ _ (fun _ => m _) (h i),
        B.mono _ _ _ _ (fun _ => m _) g⟩
    · exact (signedSide (D i) b).mono _ _ _ _ (fun _ => m _)

variable {K : I → Tree A → Prop} {B : Test (larger J) (Signals A I) Q}
  {D : ∀ i, Test J A (S i)} {r : ∀ i, S i}

theorem attached_win (e : ∀ i t, Accept (D i) (r i) t ↔ K i t) {t : Tree A} {b : Bool} {q : Q}
    (h : Win (run (attachSides B D r) t) b ([],.inl q)) :
    Win (run B (observe K t)) b ([],q) := by
  let T := attachSides B D r
  let f : Pos Q → Pos (LayerState Q S) := fun z => (z.1,.inl z.2)
  have correct (i : I) (y : Bool) (u : Addr) :
      Win (run T t) true (u,.inr (y,⟨i,r i⟩)) ↔ (y = true ↔ (observe K t u).2 i) := by
    let g : Pos (S i) → Pos (LayerState Q S) := fun z => (z.1,.inr (y,⟨i,z.2⟩))
    have inj : Function.Injective g := by rintro ⟨_,_⟩ ⟨_,_⟩; simp [g]
    exact (embed (H := run T t) (run_bound (signedSide (D i) y) t) g inj
      (fun _ _ => Iff.rfl) (u,r i)).trans ((subtree_exact _ _ _ _).trans
      ((signed_accept _ _ _ _).trans (iff_congr Iff.rfl (e _ _))))
  obtain ⟨P,m⟩ := h
  refine ⟨⟨fun z => P.dom (f z),fun z k y => P.edge (f z) k (f y),?_,
    fun _ _ _ a => P.stay _ _ _ a,fun u k a => P.parity (f ∘ u) k a⟩,m⟩
  rintro ⟨u,s⟩ d
  have play := P.play _ d
  cases b
  · intro bad
    apply play
    refine ⟨(observe K t u).2,?_,bad⟩
    intro i
    let y := decide ((observe K t u).2 i)
    have w := (one_step (run_bound T t) _).mp ((correct i y u).mpr decide_eq_true_iff)
    exact (signedSide (D i) y).mono _ _ _ _ (fun _ a z => excludes a ⟨P,P.stay _ _ _ z⟩) w
  · obtain ⟨v,check,runB⟩ := play
    have eq : v = (observe K t u).2 := by
      funext i
      apply propext
      refine decide_eq_true_iff.symm.trans ((correct i (decide (v i)) u).mp ?_)
      apply (one_step (run_bound T t) _).mpr
      exact (signedSide (D i) _).mono _ _ _ _ (fun _ z => ⟨P,P.stay _ _ _ z⟩) (check i)
    subst v
    exact runB

end SyntaxCode
end Index
