module
public import Index.BoxMachines
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Effective Compile
set_option maxHeartbeats 1000000
variable {J K : Band} {A Q X Y : Type} {e : Edges X} {l : X → Letter J}
  {x : X} {p : Trio}

theorem full_asCall (a : Expression (up J) Q A) : FullCall (asCall a) := by
  induction a with
  | leaf d => exact (pass_functional (word_path d) false (fun _ => True)).mpr trivial
  | neg _ ih => exact ih
  | call b g f ih => exact fun y => ⟨ih y,id,⟨rfl,fun _ _ => rfl⟩,y,rfl⟩

theorem prune_asCall (a b : Expression (up J) Q A) (h : Pruned (asCall a) b) : b = a := by
  induction a generalizing b with
  | leaf d =>
    rw [asCall] at h
    cases h with
    | @leaf _ k r =>
      have v : k = d := pass_all
        ((pass_functional (word_path d) false (· = d)).mpr rfl) _ r
      rw [v]
  | neg a ih =>
    rw [asCall] at h
    cases h with
    | neg r => rw [ih _ r]
  | call b g f ih =>
    rw [asCall] at h
    cases h with
    | @game _ _ _ t a s r =>
      have k : t = id := by
        funext u
        induction u with
        | nil => exact s.1
        | cons d u p => exact (show t (d::u) = d::t u from s.2 u d).trans (congrArg (d :: ·) p)
      subst t
      have aeq : a = f := funext fun u => ih u _ (r u)
      rw [aeq]
      rfl

variable [Listable Q] [Listable A] {M : MachineRule Q A} {s : Config Q A} {k : ℕ}

-- A projection may discard realizations but may never invent a displayed
-- expression. Its witnesses may select different successors on each visit.
def Projects (e : Edges X) (x : X) (l : X → Letter J) (v : Call J Y Q A) :=
  FullCall v ∧ ∀ a, Pruned v a → ∃ t, Resolution e x t ∧ ReadsBoard (l ∘ t) a

def BaseAt (h : ValidCover J p) (e : Edges X) (l : X → Letter J) (x : X) :=
  Win (choiceGame false e l (givenU h).test) true (x,(givenU h).start)

def SignedAt (h : ValidCover J p) (e : Edges X) (l : X → Letter J) (x : X) (i : Bool) :=
  Win (choiceGame false e l (guardedSign h i).test) true (x,(guardedSign h i).start)

theorem base_resolves (h : ValidCover J p) (d : MachineTables J M s k p)
    (u : BaseAt h e l x) (t : Tree X) (r : Resolution e x t) :
    ∃ a : Expression (up J) Q A, ReadsBoard (l ∘ t) a ∧ AllLeaves Enlarged a := by
  apply read_prescribed (M := M)
  rw [← d.1]
  exact ((givenU h).spec _).mp (box_resolution u t r)

theorem projection_exists (h : ValidCover J p) (d : MachineTables J M s k p)
    (m : FullEdges e) (u : BaseAt h e l x) :
    ∃ v : Call J Addr Q A, Projects e x l v := by
  obtain ⟨t,r⟩ := some_resolution m x
  obtain ⟨a,f,_⟩ := base_resolves h d u t r
  exact ⟨asCall a,full_asCall a,fun b p => ⟨t,r,(prune_asCall a b p).symm ▸ f⟩⟩

variable [Nonempty Y] {v : Call J Y Q A}

theorem projection_enlarged (h : ValidCover J p) (d : MachineTables J M s k p)
    (u : BaseAt h e l x) (w : Projects e x l v) : All Enlarged v := by
  apply (pruning_all v w.1 _).mpr
  intro a r
  obtain ⟨t,f,b⟩ := w.2 _ r
  obtain ⟨a',b',y⟩ := base_resolves h d u t f
  exact (read_unique b' b) ▸ y

theorem projection_forced (h : ValidCover J p) (d : MachineTables J M s k p)
    {i : Bool} (u : SignedAt h e l x i) (w : Projects e x l v) :
    must M (Beginnings s k) i v := by
  apply pruning_forces _ _ _ _ w.1
  intro a r
  obtain ⟨t,f,b⟩ := w.2 _ r
  have z := (guarded_tree h i _).mp (box_resolution u t f)
  rw [congrFun d.2 i] at z
  exact read_sign z b

-- The input consists of the raw graph and any admissible projection.
-- It remains to implement one such family by finite mixed control.
theorem boxed_halting [Fintype Q] [Fintype A] (width : 3 ≤ J.width)
    (h : ValidCover J p) (d : MachineTables J M s k p) (zero : s.head = 0)
    (stop : Effective.Stops M s) :
    ∃ (Z : Type) (_ : Fintype Z) (B : Reader (Glyph Q A) Z) (C : Panel J J),
      (∀ i, Tested J i (fun y => bit (Reads B) y i)) ∧
      ∀ (X : Type) (e : Edges X), FullEdges e → ∀ (l : X → Letter J) x,
        (BaseAt h e l x → ∃ v : Call J Addr Q A, Projects e x l v) ∧
        ∀ (Y : Type) [Nonempty Y] (v : Call J Y Q A), Projects e x l v →
          (BaseAt h e l x → All Enlarged v ∧ ∃ i, succeeds C (Reads B) v i) ∧
          ∀ i, SignedAt h e l x i → ∀ j, succeeds C (Reads B) v j ↔ j = i := by
  obtain ⟨Z,f,B,C,w,g⟩ := halting_calls width width M s k zero stop
  refine ⟨Z,f,B,C,w,fun X e m l x => ⟨projection_exists h d m,?_⟩⟩
  intro Y _ v a
  have u := (g Y).1
  constructor
  · intro r
    have v' := projection_enlarged h d r a
    obtain ⟨i,_,z⟩ := (u.1 v).mp v'
    exact ⟨v',i,z⟩
  · intro i r j
    obtain ⟨⟨b,q⟩,n⟩ := u.2 i v (projection_forced h d r a)
    refine ⟨fun y => ?_,fun e => e.symm ▸ q⟩
    by_contra ne
    have k : j = !i := by cases j <;> cases i <;> simp_all only [Bool.not_true,Bool.not_false,not_true_eq_false]
    exact n ⟨b,k ▸ y⟩

end SerialProof
end Index
