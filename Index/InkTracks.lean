module
public import Index.InkWires
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

variable (al : Listing (Ink K X)) (bl : Listing (Base K X)) (v : ℕ → Twins (Ink K X))

def baseAddress : Port K X Empty → Addr
  | .inl b => false :: List.replicate (((alphabet bl).map ax).idxOf (ax (letterId bl b))) true
  | .inr (_,z) => nomatch z

theorem first_address (n : ℕ) (b : Base K X) :
    address al bl v n (.inl b) = baseAddress bl (.inl b) := by
  have h : ax (letterId bl b) ∈ (alphabet bl).map ax :=
    List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨b,bl.all _,rfl⟩,rfl⟩
  simp only [address,ordinal,pins,pinId,baseAddress,List.idxOf_append_of_mem h]

abbrev baseLit := panel (K := K) (baseAddress bl)
def repeats (n : ℕ) (t : View K) :=
  ∃ i u a b, mark (lit al bl v n t u) i a ∧ mark (lit al bl v n t u) i b ∧ a ≠ b

theorem fault_eq (n : ℕ) (t : View K) :
    fault (lit al bl v n t) ↔ fault (baseLit bl t) ∨ repeats al bl v n t := by
  have h (u : Addr) (a : Option (Letter K)) :
      tag (lit al bl v n t u) a = tag (baseLit bl t u) a := by
    simp only [tag,lit,panel,Function.comp_apply,sample,socket,baseLit,first_address]
  constructor
  · rintro ⟨u,⟨a,b,p,q,r⟩|⟨i,a,b,p,q,r⟩⟩
    · exact .inl ⟨u,.inl ⟨a,b,h u a ▸ p,h u b ▸ q,r⟩⟩
    · exact .inr ⟨i,u,a,b,p,q,r⟩
  · rintro (⟨u,⟨a,b,p,q,r⟩|⟨_,e,_⟩⟩|⟨i,u,a,b,p,q,r⟩)
    · exact ⟨u,.inl ⟨a,b,(h u a).symm ▸ p,(h u b).symm ▸ q,r⟩⟩
    · cases e
    · exact ⟨u,.inr ⟨i,a,b,p,q,r⟩⟩

variable {f : Device (RawTriple × ℕ)} (w : Connected al bl v f)
include w in
theorem repeats_ready : Emits al v (repeats al bl v) := by
  have d (i : Bool) : Emits al v (fun n t => ∃ u a b, mark (lit al bl v n t u) i a ∧
      mark (lit al bl v n t u) i b ∧ a ≠ b) := by
    refine ⟨_,fun n => scan_some (hl := pins_rec al bl) (hr := dup_rec (records_rec al) (ix_rec i))
      (P := fun p : Pin al v n → Prop => ∃ a b, p (.inr (i,a)) ∧ p (.inr (i,b)) ∧ a ≠ b) (w n)
      (fun _ _ m ⟨a,b,h,g,r⟩ => ⟨a,b,m _ h,m _ g,r⟩) ?_⟩
    exact dup_exact (j := ix i) _ (fun z => .inr (i,z)) (w n).inj (record_inj al (v n))
      (records_eq al (v n false) (v n)) (fun _ => rfl)
  exact ((d false).join (d true)).congr (by intro n t; simp only [repeats,Bool.exists_bool])

variable [Fintype X]
include w in
theorem fault_ready : Emits al v (fun n t => fault (lit al bl v n t)) :=
  ((fixed_family (stream al v) (letter_inj (listPair (boards K) listBool))
    (ordered_forget (display_order (baseAddress bl) K (conflict_test K)))).join
      (repeats_ready al bl v w)).congr (fun n t => (fault_eq al bl v n t).symm)

include w in
theorem record_ready {U : Page K X → Prop} (p : OrderedLanguage below K U) :
    Emits al v (fun n t => record U (lit al bl v n t)) := by
  have h := fixed_family (stream al v) (letter_inj (listPair (boards K) listBool))
    (ordered_forget (display_order (baseAddress bl) K (record_test p)))
  apply (h.join (repeats_ready al bl v w)).congr
  intro n t
  have eq (u : Addr) : supports (lit al bl v n t u) = supports (baseLit bl t u) := by
    funext a
    cases a <;> simp only [supports,pixel,tag,lit,panel,Function.comp_apply,sample,socket,baseLit,first_address]
  change record U (baseLit bl t) ∨ _ ↔ _
  simp only [record,scanSlot,best,eq,fault_eq]
  exact or_right_comm

include w in
theorem tracks_ready (width : 3 ≤ K.width) :
    Emits al v (fun n t => honest (attest al v n) (lit al bl v n t)) := by
  obtain ⟨d,h⟩ := fault_ready al bl v w
  have track (i : Bool) : Emits al v (fun n t =>
      evidence i ((attest al v n).correct i) (lit al bl v n t)) := by
    refine ⟨_,fun n => (track_exact (hl := pins_rec al bl) (hs := records_rec al)
      (hj := ix_rec i) (w n) (fun z => .inr (i,z)) (records_eq al (v n false) (v n))
      (fun _ => rfl) (check_exact al _ _ i _ (even_adjacent width))
      _ (fun _ a ⟨u,e⟩ => a ⟨u,.inr ⟨i,e⟩⟩) (h n)).congr ?_⟩
    intro t
    by_cases neg : fault (lit al bl v n t)
    · exact iff_of_true (.inl neg) (.inl neg)
    apply or_congr_right
    exact exists_congr fun z => and_congr_left fun _ =>
      ⟨fun a u => ⟨a u,fun b l => Classical.byContradiction
        (fun bad => neg ⟨u,.inr ⟨i,b,z u,l,a u,bad⟩⟩)⟩,fun a u => (a u).1⟩
  exact ((track false).meet (track true)).congr (by intro n t; simp only [honest,Bool.forall_bool])

end Cost
end Index
