module
public import Index.InstanceSides
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable {R : Interface J A} {ac : A → ℕ} {f : Device (RawTriple × ℕ)}

abbrev Built (J : Band) (ac : A → ℕ) (P : Instance J → Tree A → Prop) :=
  Family data ac J P

theorem conflict (w : Wired f ac R) :
    Built J ac (fun c t => Clash (localSide R c t)) := by
  let al := boards J
  have b : Built J ac (fun c t => Collision (localSide R c t).baseBits) := by
    refine ⟨_,fun c => scan_some (hl := slots_rec al) (hr := dup_rec
      (Primrec.const (α := RawTriple) (alphabet al)) ax_rec)
      (P := fun v : Channel c → Prop => ∃ a b, v (.inl a) ∧ v (.inl b) ∧ a ≠ b) (w c)
      (fun _ _ m ⟨a,b,h,g,n⟩ => ⟨a,b,m _ h,m _ g,n⟩) ?_⟩
    exact dup_exact _ Sum.inl (w c).inj (letter_inj al) rfl (fun _ => rfl)
  have d (i : Bool) : Built J ac (fun c t => Collision ((localSide R c t).certBits i)) := by
    refine ⟨_,fun c => scan_some (hl := slots_rec al) (hr := dup_rec (records_rec al) (ix_rec i))
      (P := fun v : Channel c → Prop => ∃ a b, v (.inr (i,a)) ∧ v (.inr (i,b)) ∧ a ≠ b) (w c)
      (fun _ _ m ⟨a,b,h,g,n⟩ => ⟨a,b,m _ h,m _ g,n⟩) ?_⟩
    exact dup_exact _ (fun z => .inr (i,z)) (w c).inj (record_inj al c.v)
      (records_eq al c.u c.v) (ix_eq _ _)
  exact (b.join ((d false).join (d true))).congr (by intro c t; simp only [Clash,Bool.exists_bool])

theorem mismatch (w : Wired f ac R) (i : Bool) :
    Built J ac (fun c t => Mismatch (cert c) (localSide R c t) i) := by
  refine ⟨_,fun c => scan_some (hl := slots_rec (boards J)) (hr := unequal_rec (boards J) i)
    (P := fun v : Channel c → Prop => ∃ a b, v (.inl a) ∧ v (.inr (i,b)) ∧ a ≠ b.1) (w c)
    (fun _ _ m ⟨a,b,h,g,n⟩ => ⟨a,b,m _ h,m _ g,n⟩) (unequal_exact c i)⟩

theorem base_ready (w : Wired f ac R) :
    Built J ac (fun c t => let s := localSide R c t; Clash s ∨ BaseOK (U c) s) := by
  obtain ⟨d,h⟩ := conflict w
  refine ⟨_,fun c => track_exact (hl := slots_rec (boards J))
    (hs := Primrec.const (α := RawTriple) (alphabet (boards J))) (hj := ax_rec) (w c)
    Sum.inl (dl := boards J) rfl (fun _ => rfl) (union_exact (boards J) c.u c.v c.band)
    _ (fun _ a e => a (.inl e)) (h c)⟩

theorem cert_ready (width : 3 ≤ J.width) (w : Wired f ac R) :
    Built J ac (fun c t => let s := localSide R c t; Clash s ∨ CertOK (cert c) s) := by
  obtain ⟨d,h⟩ := conflict w
  have track (i : Bool) : Built J ac (fun c t => let s := localSide R c t
      Clash s ∨ ∃ z, Full (s.certBits i) z ∧ (cert c).correct i z) := by
    refine ⟨_,fun c => track_exact (hl := slots_rec (boards J))
      (hs := records_rec (boards J)) (hj := ix_rec i) (w c) (fun z => .inr (i,z))
      (records_eq _ _ _) (ix_eq _ _) (check_exact (boards J) c.u c.v i _ (even_adjacent width))
      _ (fun _ a e => a (.inr ⟨i,e⟩)) (h c)⟩
  apply ((track false).meet (track true)).congr
  intro c t
  simp only [CertOK,Bool.forall_bool]
  tauto

noncomputable def response (R : Interface J A) (c : Instance J) (t : Tree A) :=
  decode (U c) (cert c) (localSide R c t)

noncomputable def askWide (R : Interface J A) (c : Instance J) (j : Request) (t : Tree A) :=
  answersWide (U c) (cert c) (localSide R c t) j

theorem side_ready (width : 3 ≤ J.width) (w : Wired f ac R) :
    Built J ac (fun c t => response R c t ≠ .bottom) ∧
    Built J ac (fun c t => response R c t = .top) ∧
    ∀ j, Built J ac (fun c => askWide R c j) := by
  have b := base_ready w
  have a := cert_ready width w
  have u := fun i => (conflict w).join (mismatch w i)
  refine ⟨(b.join a).congr ?_,(b.meet (a.meet ((u false).meet (u true)))).congr ?_,?_⟩
  · intro c t
    rw [response,(exceptions _ _ _).1]
    tauto
  · intro c t
    rw [response,(exceptions _ _ _).2]
    tauto
  · rintro (_|i|i)
    · exact a
    · exact (b.meet (a.meet (u (!i)))).congr (by intro c t; simp only [askWide,answersWide]; tauto)
    · exact b
end Uniform
end Effective
end Index
