module
public import Index.NamedRun
@[expose] public section
namespace Index
variable {Q : Type} [Fintype Q] (w : BuchiWord Q)

abbrev LiveNode (w : BuchiWord Q) (i : ℕ) := {p // alive w i p}
abbrev Names (w : BuchiWord Q) (i : ℕ) := LiveNode w i ↪ Fin (Fintype.card Q)

noncomputable def privateNames (i : ℕ) : Names w i where
  toFun p := Fintype.equivFin Q (Classical.choose (tree_private p.2))
  inj' := by
    intro p q e
    exact Subtype.ext (private_unique (Classical.choose_spec (tree_private p.2))
      ((Fintype.equivFin Q).injective e ▸ Classical.choose_spec (tree_private q.2)))

def KeepsNames {i : ℕ} (a : Names w i) (b : Names w (i+1)) :=
  ∀ p h k, a ⟨p,h⟩ = b ⟨p,k⟩

theorem name_extension {i : ℕ} (a : Names w i) : ∃ b : Names w (i+1), KeepsNames w a b := by
  let X := {p // alive w i p ∧ alive w (i+1) p}
  let b := privateNames w (i+1)
  let f := fun x : X => b ⟨x.1,x.2.2⟩
  let g := fun x : X => a ⟨x.1,x.2.1⟩
  have hf : Function.Injective f :=
    fun _ _ e => Subtype.ext (congrArg (fun t : LiveNode w (i+1) => t.val) (b.injective e))
  have hg : Function.Injective g :=
    fun _ _ e => Subtype.ext (congrArg (fun t : LiveNode w i => t.val) (a.injective e))
  have : Finite X := Finite.of_injective g hg
  obtain ⟨σ,h⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  exact ⟨b.trans σ.toEmbedding,fun p l r => (h ⟨p,l,r⟩).symm⟩

noncomputable def giveNames : (i : ℕ) → Names w i
  | 0 => privateNames w 0
  | i+1 => Classical.choose (name_extension w (giveNames i))

theorem keeps_names (i : ℕ) : KeepsNames w (giveNames w i) (giveNames w (i+1)) :=
  Classical.choose_spec (name_extension w (giveNames w i))

-- A name is retained only by survival of the very same vertex.
-- Reassignment to a new vertex therefore records a deletion.
variable (a : ∀ i, Names w i)
def retained (i : ℕ) (j : Fin (Fintype.card Q)) :=
  ∃ p, ∃ h : alive w i p, alive w (i+1) p ∧ a i ⟨p,h⟩ = j
def greenName (i : ℕ) (j : Fin (Fintype.card Q)) :=
  ∃ p, ∃ h : alive w (i+1) p, cleared w i p ∧ a (i+1) ⟨p,h⟩ = j

def SuccessfulName :=
  ∃ j, ¬ Often (fun i => ¬ retained w a i j) ∧ Often (fun i => greenName w a i j)

theorem name_success (ok : ∀ i, KeepsNames w (a i) (a (i+1))) :
    WordRun w ↔ SuccessfulName w a := by
  constructor
  · intro r
    obtain ⟨p,⟨n,live⟩,green⟩ := persistent_address r
    let j := a n ⟨p,live n le_rfl⟩
    have eq : ∀ i, ∀ h : n ≤ i, a i ⟨p,live i h⟩ = j := by
      intro i h
      induction i,h using Nat.le_induction with
      | base => rfl
      | succ i l ih => exact (ok i p (live i l) _).symm.trans ih
    refine ⟨j,?_,?_⟩
    · intro often
      obtain ⟨i,h,l⟩ := often n
      exact l ⟨p,_,live _ (by omega),eq i h⟩
    · intro k
      obtain ⟨i,h,l⟩ := green (max k n)
      exact ⟨i,by omega,p,_,l,eq _ (by omega)⟩
  · rintro ⟨j,last,green⟩
    obtain ⟨n,h⟩ := no_often last
    have past : ∀ i ≥ n, retained w a i j := fun i e => Classical.byContradiction (h i e)
    obtain ⟨p,b,_,e⟩ := past n le_rfl
    have fixed : ∀ i ≥ n, ∃ c : alive w i p, a i ⟨p,c⟩ = j := by
      intro i r
      induction i,r using Nat.le_induction with
      | base => exact ⟨b,e⟩
      | succ i l ih =>
        obtain ⟨c,d⟩ := ih
        obtain ⟨q,g,u,v⟩ := past i l
        have eq : q = p := congrArg Subtype.val ((a i).injective (v.trans d.symm))
        subst q
        exact ⟨u,(ok i p c u).symm.trans d⟩
    apply green_address_run
    refine ⟨p,⟨n,fun i l => (fixed i l).choose⟩,?_⟩
    intro k
    obtain ⟨i,l,q,g,u,v⟩ := green (max k n)
    obtain ⟨c,d⟩ := fixed (i+1) (by omega)
    have eq : q = p := congrArg Subtype.val ((a _).injective (v.trans d.symm))
    exact ⟨i,by omega,eq ▸ u⟩

theorem named_tree_criterion : WordRun w ↔ SuccessfulName w (giveNames w) :=
  name_success w _ (keeps_names w)

end Index
