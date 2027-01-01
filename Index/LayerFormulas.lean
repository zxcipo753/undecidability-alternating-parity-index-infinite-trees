module
public import Index.LayeredTests
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
open Effective Effective.Uniform Compile
set_option maxHeartbeats 1800000
variable {J : Band} {A I Q V : Type} {S : I → Type}

variable {W Y : Type} {K : Band} {n : ℕ}

def Independent (K : Band) (n : ℕ) (L : Tree A → Addr → Prop) :=
  ∀ (W : Type) (g : Depths W), ∃ q : Mu K Unit A W, Blocks n g q ∧
    (∀ w, ¬ q.free w) ∧ ∀ t e, meaning t (toTree q) e = L t

theorem transform_blocks (p : Mu J Unit Y V) (d : Depths V) (a : Blocks n d p)
    (c : Color J → Color K) (eq : ∀ i, EvenP (color K (c i)) = EvenP (color J i))
    (T : Tree A → Tree Y)
    (atoms : ∀ l : Y → Bool, Independent K n (fun t u => l (T t u) = true))
    (f : V → W) (g : Depths W) (same : ∀ v, g (f v) = d v) :
    ∃ q : Mu K Unit A W, Blocks n g q ∧
      (∀ v, p.free v → q.free (f v)) ∧ (∀ w, q.free w → ∃ v, p.free v ∧ f v = w) ∧
      ∀ t e, meaning t (toTree q) e = meaning (T t) (toTree p) (e ∘ f) := by
  induction p generalizing W with
  | atom l =>
    obtain ⟨q,h,u,m⟩ := atoms l W g
    exact ⟨q,h,fun _ k => False.elim k,fun w k => (u w k).elim,m⟩
  | var v => exact ⟨.var (f v),trivial,fun _ e => congrArg f e,fun _ y => ⟨v,rfl,y⟩,fun _ _ => rfl⟩
  | dia _ p i =>
    obtain ⟨q,h,u',u,m⟩ := i _ a f g same
    refine ⟨.dia () q,h,u',u,fun t e => ?_⟩
    funext x
    exact congrFun (m t e) _
  | box _ p i =>
    obtain ⟨q,h,u',u,m⟩ := i _ a f g same
    refine ⟨.box () q,h,u',u,fun t e => ?_⟩
    funext x
    exact congrFun (m t e) _
  | conj p r i j =>
    obtain ⟨q,h,u',u,m⟩ := i _ a.1 f g same
    obtain ⟨s,k,v',v,o⟩ := j _ a.2 f g same
    refine ⟨.conj q s,⟨h,k⟩,fun v => Or.imp (u' v) (v' v),?_,fun t e => ?_⟩
    · rintro w (l|l)
      · obtain ⟨z,b,x⟩ := u _ l
        exact ⟨_,.inl b,x⟩
      · obtain ⟨z,b,x⟩ := v _ l
        exact ⟨_,.inr b,x⟩
    · funext x
      simp only [toTree,twins,meaning,OrderHom.coe_mk,chooseAt,Bool.forall_bool,
        Bool.false_eq_true,ite_false,ite_true,m,o]
  | disj p r i j =>
    obtain ⟨q,h,u',u,m⟩ := i _ a.1 f g same
    obtain ⟨s,k,v',v,o⟩ := j _ a.2 f g same
    refine ⟨.disj q s,⟨h,k⟩,fun v => Or.imp (u' v) (v' v),?_,fun t e => ?_⟩
    · rintro w (l|l)
      · obtain ⟨z,b,x⟩ := u _ l
        exact ⟨_,.inl b,x⟩
      · obtain ⟨z,b,x⟩ := v _ l
        exact ⟨_,.inr b,x⟩
    · funext x
      simp only [toTree,twins,meaning,OrderHom.coe_mk,chooseAt,Bool.exists_bool,
        Bool.false_eq_true,ite_false,ite_true,m,o]
  | bind y p i =>
    obtain ⟨k,b,h,kn,z⟩ := a
    let r := (EvenP (color J y),k)
    have g' : ∀ v, extendEnv g r (Option.map f v) = extendEnv d r v := by
      rintro (_|v)
      · rfl
      · exact same v
    obtain ⟨q,m,u',u,t⟩ := i _ z (Option.map f) _ g'
    refine ⟨.bind (c y) q,?_,fun v => u' (some v),?_,?_⟩
    · simp only [Blocks,eq]
      refine ⟨k,?_,?_,kn,m⟩
      · rcases b with l|⟨v,l,w⟩
        · exact .inl l
        · exact .inr ⟨f v,u' (some v) l,by rw [same,w]⟩
      · rintro j (l|⟨w,l,rfl⟩)
        · exact h _ (.inl l)
        obtain ⟨_|v,d',e⟩ := u _ l
        · contradiction
        cases Option.some.inj e
        exact h _ (.inr ⟨v,d',by rw [same]⟩)
    · intro w l
      obtain ⟨_|v,d',e⟩ := u _ l
      · contradiction
      exact ⟨v,d',Option.some.inj e⟩
    · intro x e
      simp only [toTree,meaning,OrderHom.coe_mk,eq]
      apply congrArg
      apply OrderHom.ext
      funext R
      have a' : extendEnv e R ∘ Option.map f = extendEnv (e ∘ f) R := by
        funext v
        cases v <;> rfl
      exact (t _ _).trans (congrArg _ a')


end SyntaxCode
end Index
