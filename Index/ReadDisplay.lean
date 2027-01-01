module
public import Index.CallPruning
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Effective Compile
set_option maxHeartbeats 700000
variable {J : Band} {A Q G : Type}

-- Read the full truth set of marker games, without decoding an original
-- letter. This also works on displays which are not principal downsets.
inductive WordView [Listable G] : Board J → Display G → Prop where
  | stop {t : Board J} (h : (t []).1 = false) : WordView t []
  | more {t : Board J} {d : Display G} (h : (t []).1 = true)
      (r : WordView (subtree t [false]) d) :
      WordView t ((fun a => W (probe a (places (Sym G)) (subtree t [true]))) :: d)

variable [Listable G]

theorem view_unique {t : Board J} {d k : Display G} (r : WordView t d) (s : WordView t k) :
    d = k := by
  induction r generalizing k with
  | stop h =>
    cases s with
    | stop => rfl
    | more l => exact (Bool.false_ne_true (h.symm.trans l)).elim
  | more h _ ih =>
    cases s with
    | stop l => exact (Bool.false_ne_true (l.symm.trans h)).elim
    | more _ s => rw [ih s]

theorem spine_view {t : Board J} {z : List (Sym G)} (p : Compile.Spine J z t) :
    WordView t (principal z) := by
  induction p with
  | stop => exact .stop rfl
  | @cons a z t g bits r ih =>
    let u := joinAt (pad J) t (hub (pad J) g (places (Sym G)))
    have tail : WordView (subtree u [false]) (principal z) := by
      simpa only [u,join_children,Bool.false_eq_true,ite_false] using ih
    have v : (fun i => W (probe i (places (Sym G)) (subtree u [true]))) =
        (fun i => orderSym i a) := by
      funext i
      rw [show subtree u [true] = hub (pad J) g (places (Sym G)) from
        (join_children _ _ _ _).trans (ite_eq_left rfl),probe_hub _ _ _ _ (mem_places i)]
      exact propext (bits i)
    change WordView u ((fun i => orderSym i a) :: principal z)
    rw [← v]
    exact .more rfl tail

theorem supported_view {t : Board J} {x : List G} {i : Bool} (a : Compile.FitsSpine i x t) :
    ∃ d, WordView t d ∧ List.Forall₂ (fun y S => S (.inl (i,y))) x d := by
  induction a with
  | stop h => exact ⟨[],.stop h,.nil⟩
  | cons h b _ ih =>
    obtain ⟨d,r,p⟩ := ih
    exact ⟨_,.more h r,.cons b p⟩

variable [Listable Q] [Listable A]
variable {M : MachineRule Q A} {t : Board J} {d : Word Q A}

theorem enlarged_view (u : Compile.enlargedLeaf J M t) :
    ∃ d : Word Q A, WordView t d ∧ Enlarged d := by
  obtain ⟨i,x,s,k⟩ := u
  obtain ⟨d,a,p⟩ := supported_view s
  exact ⟨d,a,x,k,i,p⟩

theorem original_view (r : WordView t d) (h : Compile.Domain J M t) : Original M d := by
  obtain ⟨z,v,k⟩ := h
  exact ⟨z,v,view_unique r (spine_view k)⟩

theorem shown_view (r : WordView t d) {P : Text Q A → Prop}
    (h : Compile.wordTree J (Tagged P) t) : Shows P d := by
  obtain ⟨_,⟨i,x,v,rfl⟩,k⟩ := h
  exact ⟨i,x,v,view_unique r (spine_view k)⟩

end SerialProof
end Index
