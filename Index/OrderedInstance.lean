module
public import Index.OrderedBridge
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1300000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open SyntaxCode Effective Compile

theorem gap_family (width : 3 ≤ J.width) (lt : J.width < G.width)
    (P : ℕ → Prop) (hp : REPred P) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, ∃ a : Mu J Unit Bool Empty,
      number listBool (· ≤ ·) a = f n ∧ a.ranked Empty.elim ∧ Bounds G (P n) a := by
  obtain ⟨A,Q,fa,ia,fq,M,a,b,c,k⟩ := loaded_source P hp
  let _ : Listable Q := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  let _ : Listable A := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  let K := up G
  let init := fun n => loaded M (a :: b :: List.replicate n c)
  let V := inputSign M a b c K
  have high : 3 ≤ K.width := show 3 ≤ G.width by omega
  obtain ⟨D,f,U,r,ord,u⟩ := union_ordered width K Q (Sheet A)
  have eq : Accept U r = UnionInk K Q (Sheet A) := funext fun t => propext (u t)
  obtain ⟨L,S,l,B,q,h⟩ := witnesses_exist K M a b c
  have nm : ∀ n, NoMeet (Accept U r) (V n) := by
    rw [eq]
    exact fun i => loaded_rendered_no_meet K M (init i) (i+2)
  refine gap_bridge width lt rfl P U r ord B q V h nm ?_ ?_ ?_ ?_
  · intro n
    rw [eq]
    exact loaded_signed_sub K M (init n) (n+2)
  · rw [eq]
    exact union_ordered high K Q (Sheet A)
  · intro n y
    exact universal_box (s := init n) (k := n+2) (M := M) high width U r ord u rfl ((k n).mpr y)
  · intro n no
    rw [eq]
    exact fun g' => no ((k n).mp ((loaded_ink_cover_iff high M (init n) (n+2) rfl).mp g'))

end OrderedGraph
end Index
