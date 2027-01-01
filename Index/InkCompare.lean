module
public import Index.InkTracks
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

variable (al : Listing (Ink K X)) (bl : Listing (Base K X)) (v : ℕ → Twins (Ink K X))

def needed : Ink K X → Base K X → Prop
  | .inl a, b => b = .inl (some a)
  | .inr _, .inl a => a = none
  | .inr S, .inr p => S p

noncomputable def requiredPins (a : Ink K X) :=
  (bl.states.filter (fun b => decide (needed a b))).map (fun b => ax (letterId bl b))

noncomputable def excluded (a : Ink K X) :=
  (al.states.filter (fun b => decide (¬ below a b))).map (letterId al)

noncomputable def patterns :=
  al.states.map (fun a => (requiredPins bl a,excluded al a))

noncomputable def mismatchBit (i : Bool) (z : RawTriple × List ℕ) :=
  (patterns al bl).any fun p => (p.1.all fun j => z.2.contains j) &&
    (records al z.1).any fun b => z.2.contains (ix i b) && p.2.contains (unpackN b : File).1

theorem mismatch_rec (i : Bool) : Primrec (mismatchBit al bl i) := by
  change Primrec (fun z => mismatchBit al bl i z)
  unfold mismatchBit
  exact anyP (.const _) (andP (allP (fstP .snd) (hasP (sndP (fstP .fst)) .snd))
    (anyP ((records_rec al).comp (fstP .fst))
      (andP (hasP (sndP (fstP .fst)) ((ix_rec i).comp .snd))
        (hasP (sndP (sndP .fst)) (fstP (unpackP (X := File) .snd))))))

theorem required_iff (n : ℕ) (s : Pin al v n → Prop) (a : Ink K X) :
    (requiredPins bl a).all (fun j => (bitsN (sockets al bl v n) (pinId al bl v n) s).contains j)
      = true ↔ supports s a := by
  have h (b : Base K X) : ax (letterId bl b) = pinId al bl v n (.inl b) := rfl
  simp only [requiredPins,List.all_eq_true,List.mem_map,List.mem_filter,bl.all,true_and,
    decide_eq_true_eq,forall_exists_index,and_imp]
  constructor
  · intro k
    have t : ∀ b, needed a b → s (.inl b) :=
      fun b r => (bit_at (pin_inj al bl v n) _ _ _).mp (k _ b r (h b))
    cases a
    · exact t _ rfl
    · exact ⟨t _ rfl,fun j => t (.inr j)⟩
  · rintro k _ b r rfl
    rw [h,bit_at (pin_inj al bl v n)]
    cases a with
    | inl a => exact (show b = .inl (some a) from r).symm ▸ k
    | inr S =>
      cases b with
      | inl j => rw [show j = none from r]; exact k.1
      | inr j => exact k.2 j r

theorem excluded_iff (a b : Ink K X) :
    (excluded al a).contains (letterId al b) = true ↔ ¬ below a b := by
  simp [excluded,(letter_inj al).eq_iff,al.all]

theorem mismatch_iff (n : ℕ) (s : Pin al v n → Prop) (i : Bool) :
    mismatchBit al bl i (stream al v n,bitsN (sockets al bl v n) (pinId al bl v n) s) = true
      ↔ violation (attest al v n) i s := by
  have h (z : Record al (v n)) : ix i (recordId al z) = pinId al bl v n (.inr (i,z)) := rfl
  have g (z : Record al (v n)) : (unpackN (recordId al z) : File).1 = letterId al z.1 :=
    by simp [recordId]
  simp only [mismatchBit,patterns,stream,records_eq,List.any_map,Function.comp_def,
    List.any_eq_true,al.all,(proofList al v n).all,true_and,Bool.and_eq_true,
    required_iff,h,bit_at (pin_inj al bl v n),g,excluded_iff,violation]
  exact exists_congr fun _ => ⟨fun ⟨j,b,l,r⟩ => ⟨b,j,l,r⟩,
    fun ⟨b,j,l,r⟩ => ⟨j,b,l,r⟩⟩

theorem differs_ready [Fintype X] {f : Device (RawTriple × ℕ)} (w : Connected al bl v f)
    (i : Bool) : Emits al v (fun n t => differs (attest al v n) i (lit al bl v n t)) := by
  suffices Emits al v (fun n t => ∃ u, violation (attest al v n) i (lit al bl v n t u)) from
    (fault_ready al bl v w).join this
  refine ⟨_,fun n => scan_some (hl := pins_rec al bl) (hr := mismatch_rec al bl i)
    (P := violation (attest al v n) i) (w n) ?_ (fun s => mismatch_iff al bl v n s i)⟩
  rintro x y h ⟨a,b,r,k,z⟩
  refine ⟨a,b,?_,h _ k,z⟩
  cases a
  · exact h _ r
  · exact ⟨h _ r.1,fun j e => h _ (r.2 j e)⟩

end Cost
end Index
