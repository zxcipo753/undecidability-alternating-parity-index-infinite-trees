module
public import Index.SlotSubstitution
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open SyntaxCode Effective
variable {V W B I : Type}

theorem lift_code (al : Listing A) (p : Mu J Bool A V)
    (f : V → W) (e : V → ℕ) (g : W → ℕ) (same : ∀ v, g (f v) = e v) :
    relNum al g (liftVar f p) = relNum al e p := by
  induction p generalizing W with
  | atom => rfl
  | var => simp [liftVar,relNum,same]
  | dia _ _ i | box _ _ i => rw [liftVar,relNum,relNum,i _ _ _ same]
  | conj _ _ i j | disj _ _ i j =>
    rw [liftVar,relNum,relNum,i _ _ _ same,j _ _ _ same]
  | bind c p i =>
    have s : ∀ v, SyntaxCode.names g (Option.map f v) = SyntaxCode.names e v := by
      rintro (_|v)
      · rfl
      · exact congrArg (· + 1) (same v)
    rw [liftVar,relNum,relNum,i _ _ _ s]

theorem node_comp (c : ℕ) {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) :
    Computable (fun n => node c (f n) (g n)) := by
  have r : Primrec₂ (node c) := by unfold Primrec₂ node; routine
  exact r.to_comp.comp a b

theorem many_comp (al : Listing A) (b : Bool) (e : V → ℕ)
    (f : ℕ → I → Mu J Bool A V) (l : List I)
    (h : ∀ i, Computable (fun n => relNum al e (f n i))) :
    Computable (fun n => relNum al e (many b (f n) l)) := by
  induction l with
  | nil => exact Computable.const _
  | cons i l ih =>
    cases b
    · exact node_comp 2 (h i) ih
    · exact node_comp 3 (h i) ih

variable (al : Listing (Letter (up J) × B)) (H : ℕ → Feed J K B)
  (h : ∀ i, Computable (fun n => relNum al Empty.elim (H n i)))

include h in
theorem atom_comp (e : V → ℕ) (f : Notice J → Bool) :
    Computable (fun n => relNum al e (readAtom (H n) f)) := by
  unfold readAtom
  apply many_comp
  intro a
  simp only [relNum]
  apply node_comp _ (Computable.const _)
  unfold positiveDNF
  apply many_comp
  intro s
  apply many_comp
  intro i
  exact (h i).of_eq (fun n => (lift_code _ _ _ _ _ (fun v : Empty => v.elim)).symm)

include h in
theorem insert_comp (p : Mu K Bool (Notice J) V) (e : V → ℕ) :
    Computable (fun n => relNum al e (insertQueries (H n) p)) := by
  induction p with
  | atom f => exact atom_comp al H h e f
  | var => exact Computable.const _
  | conj _ _ i j => exact node_comp 2 (i e) (j e)
  | disj _ _ i j => exact node_comp 3 (i e) (j e)
  | dia d _ i => exact node_comp 4 (node_comp 4 (i e) (.const d.toNat)) (.const 0)
  | box d _ i => exact node_comp 5 (node_comp 5 (i e) (.const d.toNat)) (.const 0)
  | bind c _ i => exact node_comp 6 (.const c.val) (i (SyntaxCode.names e))

include h in
theorem skeleton_numbers (L : Alphabet (Letter (up J))) (bl : Listing B) (R : B → B → Prop)
    (ready : ∀ n i, Ready Empty.elim (varyBit R) (H n i))
    (p : Mu K Bool (Notice J) Empty) (k : Ready Empty.elim rises p) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, ∃ q : Mu K Unit B Empty,
      SyntaxCode.number bl R q = f n ∧ Ready Empty.elim R q ∧
      ∀ (X : Type) (M : Frame Unit B X) x,
        interp M q Empty.elim x ↔ (liveTest L.tags.length).holds M x ∧
          (serialBody (decodeFrame L M)).gfp x ∧
          interp (sampleAt (decodeFrame L M) (H n)) p Empty.elim x := by
  obtain ⟨g,c,t⟩ := serial_compiler L al bl R K
  refine ⟨_,c.to_comp.comp (insert_comp al H h p Empty.elim),fun n => ?_⟩
  obtain ⟨a,b⟩ := insert_ready _ (ready n) p Empty.elim k.1
  obtain ⟨q,v,m,u,w⟩ := t _ a
  refine ⟨q,v,⟨m,u b⟩,fun X M x => ?_⟩
  rw [w,insert_eval _ _ k.2]

end SerialProof
end Index

