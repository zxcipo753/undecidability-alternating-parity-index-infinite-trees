module
public import Index.ReturnGame
@[expose] public section
namespace Index
variable {A Q V : Type} {J : Band} {D : OpenGame J A Q (Option V)}
    {c : Color J} {r : V → Color J} {L : Option V → Prop}
    (s : Q) (ok : Scoped D (extendEnv r c) L) (t : Tree A) (e : Env V)

theorem tie_fixed :
    succeeds (tie D s c ok) s t e =
      succeeds D s t (extendEnv e (succeeds (tie D s c ok) s t e)) := by
  let F := tie D s c ok
  funext u
  apply propext
  refine ⟨tie_escape,fun h => ?_⟩
  apply (determined (open_bound F t e) (u,s)).resolve_right
  exact fun w => excludes h (tie_escape w)

theorem tie_correct (f : Nodes →o Nodes)
    (spec : ∀ U, f U = succeeds D s t (extendEnv e U)) :
    succeeds (tie D s c ok) s t e = fixed (EvenP (color J c)) f := by
  let w := succeeds (tie D s c ok) s t e
  have eq : f w = w := (spec w).trans (tie_fixed s ok t e).symm
  cases sign : EvenP (color J c)
  · change w = f.lfp
    apply le_antisymm
    · refine f.le_lfp ?_
      intro U pre u h
      by_contra no
      apply excludes h
      refine tie_resume (U := U) sign ?_ no
      intro v n
      apply (determined (open_bound _ _ _) (v,s)).resolve_left
      exact fun a => n (pre v (by rw [spec]; exact a))
    · exact f.lfp_le eq.le
  · change w = f.gfp
    apply le_antisymm
    · exact f.le_gfp eq.ge
    · refine f.gfp_le ?_
      intro U post u h
      apply tie_resume (U := U) (ok := ok) sign _ h
      intro v m
      have a := post v m
      rw [spec] at a
      exact a

end Index
