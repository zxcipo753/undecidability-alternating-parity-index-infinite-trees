module
public import Index.LayeredTests
@[expose] public section
namespace Index
namespace SyntaxCode
open scoped Classical
open Effective Effective.Uniform Compile
set_option maxHeartbeats 1800000
variable {J : Band} {A I Q V : Type} {S : I → Type}

def layerStage : LayerState Q S → ℕ
  | .inl _ => 0
  | .inr (b,_) => if b then 2 else 1

def raisedColor (J : Band) (c : Color J) : Color (larger J) := bump J c

def palette (J : Band) (s : ℕ) : List (Color (larger J)) :=
  (List.finRange J.width).map (if s = 2 then keep J else raisedColor J)

theorem palette_sorted (J : Band) (s : ℕ) : (palette J s).Pairwise (· < ·) := by
  unfold palette
  rw [List.pairwise_map]
  apply (List.pairwise_lt_finRange _).imp
  intro i j h
  by_cases x : s = 2
  · rw [ite_eq_left x]; exact h
  · rw [ite_eq_right x]; exact Nat.succ_lt_succ h

theorem layerStage_support (B : Test (up J) (Signals A I) Q)
    (D : ∀ i, Test J A (S i)) (r : ∀ i, S i)
    (q : LayerState Q S) (a : A) (P T : Atom (larger J) (LayerState Q S) → Prop)
    (m : ∀ w, layerStage q ≤ layerStage w.2.1 → w.2.2 ∈ palette J (layerStage w.2.1) → P w → T w) :
    (attachSides (liftHigh B) D r).delta q a P → (attachSides (liftHigh B) D r).delta q a T := by
  have low (i : I) (b : Bool) (s : S i) (l : layerStage q ≤ layerStage (.inr (b,⟨i,s⟩) : LayerState Q S)) :
      (signedSide (D i) b).delta s a (P ∘ pushSide Q S i b) →
      (signedSide (D i) b).delta s a (T ∘ pushSide Q S i b) := by
    cases b
    · apply (dualTest (D i)).mono
      intro w
      exact m _ l (List.mem_map.mpr ⟨w.2.2,List.mem_finRange _,rfl⟩)
    · apply (D i).mono
      intro w
      exact m _ l (List.mem_map.mpr ⟨w.2.2,List.mem_finRange _,rfl⟩)
  rcases q with s|⟨b,i,z⟩
  · rintro ⟨v,x,y⟩
    refine ⟨v,fun i => low i _ (r i) (Nat.zero_le _) (x i),B.mono _ _ _ _ ?_ y⟩
    intro w
    exact m _ le_rfl (List.mem_map.mpr ⟨w.2.2,List.mem_finRange _,rfl⟩)
  · exact low _ _ _ le_rfl

theorem local_layers {L : Tree A → Prop} (h : Layers J L) : LocalAt J.width Eq L := by
  obtain ⟨Y,f,K,H,k,⟨Z,g,B,q,hb⟩,e⟩ := h
  unfold Recognizes at k
  choose S d D r a using k
  let F := attachSides (liftHigh B) D r
  let G := duplicateColors F
  let T := LayerState Z S
  let s : T × Color (larger J) → ℕ := fun u => layerStage u.1
  let C : Components G J.width := {
    R := fun p v => s p ≤ s v
    refl := fun _ => le_rfl
    trans := fun x y => x.trans y
    colors := fun p => palette J (s p)
    same := fun x y => congrArg _ (le_antisymm x y)
    sorted := fun _ => palette_sorted _ _
    bound := fun _ => by simp [palette]
    support := by
      intro p z P U l
      apply layerStage_support
      intro w y b
      apply l _ y
      intro x
      exact le_antisymm x y ▸ b }
  refine ⟨_,_,inferInstanceAs (Fintype (T × Color (larger J))),G,(.inl q,base _),Prod.snd,
    fun _ _ _ _ m => F.mono _ _ _ _ (fun _ => m _ rfl),⟨C⟩,
    fun _ _ _ y _ => by cases y; exact id,fun t => ?_⟩
  refine (SerialProof.pull_game (H := run G t) (run_bound F t)
    (fun z => (z.1,z.2.1)) (fun _ _ => Iff.rfl) ([],.inl q,base _)).trans ?_
  rw [← e,← hb]
  unfold Accept
  rw [← high_run B]
  exact ⟨attached_win a,fun p => (determined (run_bound F t) _).resolve_right
    (fun z => excludes p (attached_win a z))⟩

end SyntaxCode
end Index
