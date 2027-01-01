module
public import Index.Modal
@[expose] public section
namespace Index
variable {A V R : Type} {J : Band}

theorem rename_uses (x : Modal J A V) (f : V → R) (w : R) (u : uses (renameVar f x) w) :
    ∃ v, uses x v ∧ f v = w := by
  induction x generalizing R with
  | test => exact False.elim u
  | ref v => exact ⟨v,rfl,u⟩
  | fork b x ih =>
    obtain ⟨i,m⟩ := u
    obtain ⟨v,h,e⟩ := ih i f w m
    exact ⟨v,⟨i,h⟩,e⟩
  | next d x ih => exact ih f w u
  | bind c x ih =>
    obtain ⟨_|v,h,e⟩ := ih (Option.map f) (some w) u
    · contradiction
    · exact ⟨v,h,Option.some.inj e⟩

theorem rename_numbered (x : Modal J A V) (f : V → R) (r : V → Color J) (s : R → Color J)
    (m : ∀ v, r v ≤ s (f v)) (ok : numbered r x) : numbered s (renameVar f x) := by
  induction x generalizing R with
  | test | ref => trivial
  | fork b x ih => exact fun i => ih i f r s m (ok i)
  | next d x ih => exact ih f r s m ok
  | bind c x ih =>
    refine ⟨?_,ih (Option.map f) (extendEnv r c) (extendEnv s c) ?_ ok.2⟩
    · intro w u
      obtain ⟨v,h,e⟩ := rename_uses (.bind c x) f w u
      exact e ▸ (ok.1 v h).trans (m v)
    · rintro (_|v)
      · exact le_rfl
      · exact m v

theorem replace_uses (x : Modal J A V) (f : V → Modal J A R) (w : R)
    (u : uses (replaceVar f x) w) : ∃ v, uses x v ∧ uses (f v) w := by
  induction x generalizing R with
  | test => exact False.elim u
  | ref v => exact ⟨v,rfl,u⟩
  | fork b x ih =>
    obtain ⟨i,m⟩ := u
    obtain ⟨v,h,e⟩ := ih i f w m
    exact ⟨v,⟨i,h⟩,e⟩
  | next d x ih => exact ih f w u
  | bind c x ih =>
    obtain ⟨_|v,h,e⟩ := ih (raised f) (some w) u
    · contradiction
    · obtain ⟨z,r,k⟩ := rename_uses (f v) some (some w) e
      exact ⟨v,h,Option.some.inj k ▸ r⟩

theorem replace_numbered (x : Modal J A V) (f : V → Modal J A R)
    (r : V → Color J) (s : R → Color J) (ok : numbered r x)
    (good : ∀ v, numbered s (f v)) (m : ∀ v w, uses (f v) w → r v ≤ s w) :
    numbered s (replaceVar f x) := by
  induction x generalizing R with
  | test => trivial
  | ref v => exact good v
  | fork b x ih => exact fun i => ih i f r s (ok i) good m
  | next d x ih => exact ih f r s ok good m
  | bind c x ih =>
    refine ⟨?_,ih (raised f) (extendEnv r c) (extendEnv s c) ok.2 ?_ ?_⟩
    · intro w u
      obtain ⟨v,h,e⟩ := replace_uses (.bind c x) f w u
      exact (ok.1 v h).trans (m _ _ e)
    · rintro (_|v)
      · trivial
      · exact rename_numbered (f v) some s (extendEnv s c) (fun _ => le_rfl) (good v)
    · rintro (_|v) w l
      · change none = w at l
        subst w
        exact le_rfl
      · obtain ⟨z,h,rfl⟩ := rename_uses (f v) some w l
        exact m v z h

end Index
