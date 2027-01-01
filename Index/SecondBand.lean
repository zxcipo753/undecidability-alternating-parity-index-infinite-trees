module
public import Index.Width
@[expose] public section
namespace Index
variable {J : Band} {A D : Type}

-- In the higher interval a positive query moves up two priorities.
-- A complemented query has already moved up one.
def plusTwo (J : Band) (i : Color J) : Color (larger (up J)) := bump (up J) i

theorem two_more (J : Band) (i : Color J) :
    color (larger (up J)) (plusTwo J i) = color J i + 2 := by
  simp only [color,plusTwo,bump,larger,up]
  omega

theorem two_equiv {Q : Type} (B : Test J A Q) (q : Q) (t : Tree A) :
    Accept (widen B (plusTwo J)) q t ↔ Accept B q t := by
  apply rename_index (l := List.finRange _)
  · exact fun _ _ _ _ l => B.mono _ _ _ _ (fun x => l x (by simp))
  constructor
  · intro i _
    rw [two_more,parity_succ,parity_succ,Bool.not_not]
  · intro i _ j _ h
    rw [two_more,two_more]
    exact Nat.add_le_add_right h 2

theorem two_language {L : Tree A → Prop} (h : Recognizes J L) :
    Recognizes (larger (up J)) L := by
  obtain ⟨Q,f,B,q,p⟩ := h
  exact ⟨Q,f,widen B (plusTwo J),q,fun t => (two_equiv B q t).trans (p t)⟩

theorem other_boolean_bound {L : Tree A → Prop} (h : Circuit J A L) :
    Recognizes (larger (up J)) L ∧ Recognizes (larger (up J)) (fun t => ¬ L t) := by
  induction h with
  | leaf h => exact ⟨two_language h,enlarge (complement h)⟩
  | neg _ ih => exact ⟨ih.2,iff_language ih.1 (fun _ => not_not.symm)⟩
  | conj _ _ h l => exact ⟨inter h.1 l.1,iff_language (union_test h.2 l.2) (fun _ => by tauto)⟩
  | disj _ _ h l => exact ⟨union_test h.1 l.1,iff_language (inter h.2 l.2) (fun _ => by tauto)⟩

theorem total_second [Fintype A] [Fintype D] {U : Tree A → Prop} {V : Bool → Tree A → Prop}
    {C : Certificates A D V} (width : 3 ≤ J.width) (test : Recognizes J U)
    (ok : ∀ i, Recognizes J (C.correct i)) :
    Recognizes (larger (up J)) (total (J := J) (decoder U C)) := by
  obtain ⟨n,t⟩ := exception_tests test ok
  apply implement_recolored width (plusTwo J) two_equiv (two_language n) (two_language t) _
    (standard_suitable _)
  intro i
  exact (other_boolean_bound (decoder_circuit test ok (fun x => ask (standard x) i))).1

end Index
