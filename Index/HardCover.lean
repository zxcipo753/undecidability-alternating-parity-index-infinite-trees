module
public import Index.HardPartition
@[expose] public section
namespace Index
namespace Effective
open Compile
variable {J : Band}

def ValidPair (J : Band) (x : Duo) :=
  (∃ u v, readNumber (boards J) x.1 = some u ∧ readNumber (boards J) x.2 = some v) ∧
    PairPromise J x

def ValidCover (J : Band) (x : Trio) :=
  (∃ u, readNumber (boards J) x.1 = some u ∧ u.band = J) ∧
    ValidPair J (x.2.2,x.2.1) ∧
    ∀ i t, meaningOf (boards J) (sides x.2 i) t → meaningOf (boards J) x.1 t

theorem separation_hard (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Duo, Computable f ∧ ∀ n,
      ValidPair J (f n) ∧ (p n ↔ SeparationProblem (boards J) J (f n)) := by
  obtain ⟨f,h,w⟩ := partition_hard J p hp
  obtain ⟨g,k,e⟩ := signed_pair J
  refine ⟨_,k.comp h,fun n => ?_⟩
  obtain ⟨⟨v,a,b,_⟩,r⟩ := w n
  have m : TriplePromise J (f n) := by
    rw [TriplePromise,good_exact _ v.1,good_exact _ v.2.1,good_exact _ v.2.2]
    exact ⟨a,b⟩
  obtain ⟨t,d,s,u⟩ := e (f n) m
  refine ⟨⟨t,u⟩,r.trans ?_⟩
  simp only [SeparationProblem,d,s,signs_partition width a,PartitionProblem,
    good_exact _ v.1,good_exact _ v.2.1,good_exact _ v.2.2]

theorem union_number {L : Board J → Prop} (x : FixedTable J L) :
    ∃ n, (∃ u, readNumber (boards J) n = some u ∧ u.band = J) ∧ meaningOf (boards J) n = L :=
  ⟨number (boards J) (forgetBand x),⟨_,read_number _ _,rfl⟩,meaning_number _ _⟩

theorem cover_hard (width : 3 ≤ J.width) (p : ℕ → Prop) (hp : REPred p) :
    ∃ f : ℕ → Trio, Computable f ∧ ∀ n,
      ValidCover J (f n) ∧ (p n ↔ CoverProblem (boards J) J (f n)) := by
  classical
  obtain ⟨Y,R,i,j,k,M,a,b,c,w⟩ := loaded_source _ hp
  let _ : Listable Y := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  let _ : Listable R := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  obtain ⟨f,h,e⟩ := machine_codes J M a b c
  obtain ⟨g,r,u⟩ := signed_pair J
  obtain ⟨z,valid,lang⟩ := union_number (coverCode width M)
  let F := fun n => (z,(g (f n)).2,(g (f n)).1)
  have v := r.comp h
  refine ⟨F,(Computable.const z).pair ((Computable.snd.comp v).pair (Computable.fst.comp v)),fun n => ?_⟩
  obtain ⟨_,d,s,t⟩ := e n
  let start := loaded M (a :: b :: List.replicate n c)
  have promise : TriplePromise J (f n) := by
    rw [TriplePromise,d,s,t]
    have o := seed_valid J M start (n+2)
    exact ⟨o.1,o.2.1⟩
  obtain ⟨ok,y,no,apart⟩ := u (f n) promise
  have matchV : (fun i => meaningOf (boards J) (sides (F n).2 i)) =
      Sign (Compile.Domain J M) (SeedPos J start (n+2)) (Compile.Negatives J M) := by
    funext i
    cases i <;> simp only [F,sides,Bool.false_eq_true,ite_false,ite_true,no,y,d,s,t,start]
  have eq : meaningOf (boards J) (F n).1 = Compile.prescribed J M := lang
  refine ⟨⟨valid,⟨ok,apart⟩,?_⟩,(w n).symm.trans ?_⟩
  · intro i t'
    rw [eq,congrFun matchV i]
    rintro ⟨x,_,rfl⟩
    exact forms_inclusion (Compile.enlarged_sub J M) x
  · rw [CoverProblem,eq,matchV]
    exact (seed_cover width M _ _ rfl).symm

end Effective
end Index
