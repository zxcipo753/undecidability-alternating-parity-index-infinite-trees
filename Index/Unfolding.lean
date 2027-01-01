module
public import Index.Masked
@[expose] public section
namespace Index
variable {A B : Type} (L : Alphabet A) (off : B) (t : Tree (A × B))

def directed (f : Tree A) : Tree (Bool × A) := fun u => (u.headD false,f u)

noncomputable def unfoldLayout : Layout (Bool × A × B) (Bool × B) :=
  ⟨fun a => (true,a.2.2),fun _ => (true,off),
    fun a v => (decide (v.length < (tagIndex L (a.1,a.2.1)).val),off)⟩

noncomputable def fullShape : Tree (Bool × B) := encode (unfoldLayout L off) (directed t)

def along (u v : Addr) := v ++ true::slot u

theorem along_mask (u v : Addr) : fullShape L off t (along u v) =
    (decide (v.length < (markAt L (treeSystem t) u).val),off) :=
  congrFun (encode_side (unfoldLayout L off) (directed t) u) v

inductive Corresponds : Addr → Coded L Addr → Prop where
  | head (u : Addr) : Corresponds (slot u) (original L u)
  | mid (u : Addr) : Corresponds (false::slot u) (splitNode L u)
  | side (u v : Addr) (i : Fin L.tags.length)
      (span : i.val + v.length = (markAt L (treeSystem t) u).val) :
      Corresponds (along u v) (chainNode L i)

theorem unfold_bisim :
    Bisim (masked (fullShape L off t)) (encodeFrame L (treeSystem t) off) (Corresponds L t) := by
  constructor
  · intro x y a
    change (fullShape L off t x).2 = _
    cases a with
    | head u => rw [fullShape,encode_head]; rfl
    | mid u => rw [fullShape,encode_mid]; rfl
    | side u v i h => rw [along_mask]; rfl
  · rintro x y a d _ ⟨k,j,rfl⟩
    change (fullShape L off t x).1 = true at k
    cases a with
    | head u =>
      cases j
      · exact ⟨_,Or.inl rfl,.mid u⟩
      · exact ⟨_,Or.inr rfl,.side u [] _ rfl⟩
    | mid u =>
      cases j
      · exact ⟨_,Or.inl rfl,.head (false::u)⟩
      · exact ⟨_,Or.inr rfl,.head (true::u)⟩
    | side u v i h =>
      rw [along_mask] at k
      have lt := of_decide_eq_true k
      let z : Fin L.tags.length := ⟨i.val-1,by omega⟩
      refine ⟨chainNode L z,⟨z,by simp only [z]; omega,rfl⟩,.side u (j::v) z ?_⟩
      simp only [z,List.length_cons]
      omega
  · intro x y a d z e
    cases a with
    | head u =>
      have k : (fullShape L off t (slot u)).1 = true := by rw [fullShape,encode_head]; rfl
      rcases e with rfl|rfl
      · exact ⟨_,⟨k,false,rfl⟩,.mid u⟩
      · exact ⟨_,⟨k,true,rfl⟩,.side u [] _ rfl⟩
    | mid u =>
      have k : (fullShape L off t (false::slot u)).1 = true := by rw [fullShape,encode_mid]; rfl
      rcases e with rfl|rfl
      · exact ⟨_,⟨k,false,rfl⟩,.head (false::u)⟩
      · exact ⟨_,⟨k,true,rfl⟩,.head (true::u)⟩
    | side u v i h =>
      obtain ⟨j,s,rfl⟩ := e
      have k : (fullShape L off t (along u v)).1 = true := by
        rw [along_mask]
        exact decide_eq_true (by omega)
      refine ⟨_,⟨k,false,rfl⟩,.side u (false::v) j ?_⟩
      simp only [List.length_cons]
      omega

theorem unfold_formula {J : Band} (p : Mu J Unit B Empty) :
    meaning (fullShape L off t) (unrollMu p) Empty.elim [] ↔
      interp (encodeFrame L (treeSystem t) off) p Empty.elim (original L []) := by
  rw [unroll_exact]
  exact bisim_closed (unfold_bisim L off t) p (.head [])

end Index
