module
public import Index.ReadTree
public import Index.BoxOutputs
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Effective Compile
set_option maxHeartbeats 1000000
variable {J : Band} {A Q : Type} [Listable Q] [Listable A]

def MachineTables (J : Band) (M : MachineRule Q A) (s : Config Q A) (k : ℕ) (p : Trio) :=
  meaningOf (boards J) p.1 = Compile.prescribed J M ∧
    (fun i => meaningOf (boards J) (Effective.sides p.2 i)) = RawSign J M s k

-- Retain the actual languages on both tracks of each output, in addition
-- to the feasibility equivalence. The domain table is independent of n.
theorem boxed_machine_codes [Inhabited A] (width : 3 ≤ J.width)
    (M : MachineRule Q (Sheet A)) (a b c : A) :
    ∃ f : ℕ → Trio, Computable f ∧ ∀ n,
      let s := loaded M (a :: b :: List.replicate n c)
      (f n).1 = (f 0).1 ∧ MachineTables J M s (n+2) (f n) ∧
      ∃ h : ValidCover J (f n), (∃ t, Describes h t) ∧
        (Feasible J (Accept (givenU h).test (givenU h).start)
          (fun i => Accept (guardedSign h i).test (guardedSign h i).start) ↔ Effective.Stops M s) := by
  obtain ⟨f,h,e⟩ := machine_codes J M a b c
  obtain ⟨g,r,u⟩ := signed_pair J
  obtain ⟨z,valid,lang⟩ := union_number (coverCode width M)
  let F := fun n => (z,(g (f n)).2,(g (f n)).1)
  have v := r.comp h
  refine ⟨F,(Computable.const z).pair ((Computable.snd.comp v).pair (Computable.fst.comp v)),?_⟩
  intro n start
  obtain ⟨_,d,s,t⟩ := e n
  have promise : TriplePromise J (f n) := by
    rw [TriplePromise,d,s,t]
    have o := seed_valid J M start (n+2)
    exact ⟨o.1,o.2.1⟩
  obtain ⟨ok,y,no,apart⟩ := u (f n) promise
  have matchV : (fun i => meaningOf (boards J) (Effective.sides (F n).2 i)) =
      RawSign J M start (n+2) := by
    funext i
    cases i <;> simp only [F,Effective.sides,Bool.false_eq_true,ite_false,ite_true,no,y,d,s,t,start,RawSign]
  have eq : meaningOf (boards J) (F n).1 = Compile.prescribed J M := lang
  have good : ValidCover J (F n) := by
    refine ⟨valid,⟨ok,apart⟩,?_⟩
    intro i t'
    rw [eq,congrFun matchV i]
    rintro ⟨x,_,rfl⟩
    exact forms_inclusion (Compile.enlarged_sub J M) x
  refine ⟨rfl,⟨eq,matchV⟩,good,box_description width good,(guarded_recovery good).trans ?_⟩
  rw [CoverProblem,eq,matchV]
  exact seed_cover width M _ _ rfl

end SerialProof
end Index
