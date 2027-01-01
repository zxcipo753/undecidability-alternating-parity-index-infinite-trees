module
public import Index.InkOuter
public import Index.MachineOutput
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

theorem decode_twins {S : Type} (al : Listing S) (L : ℕ → Bool → Tree S → Prop)
    (h : ∀ i, ∃ f : ℕ → ℕ, Computable f ∧ ∀ n,
      (∃ u, readNumber al (f n) = some u) ∧ meaningOf al (f n) = L n i) :
    ∃ v : ℕ → Twins S, Computable (fun n => files al (v n false) (v n)) ∧
      ∀ n i, language al (v n i) = L n i := by
  choose f c e using h
  choose t z using fun i n => (e i n).1
  have p (i : Bool) : Computable (fun n => rawOf al (t i n)) := by
    apply ((table_rec (alphabet al)).to_comp.comp (c i)).of_eq
    intro n
    rw [parse_ok,z]
    rfl
  refine ⟨fun n i => t i n,(p false).pair ((p false).pair (p true)),fun n i => ?_⟩
  rw [← (e i n).2]
  funext u
  simp [meaningOf,z]

theorem inputs_for_gap [Fintype Q] [Fintype A] [Inhabited A] (K : Band)
    (al : Listing (Ink K (Glyph Q (Sheet A)))) (M : MachineRule Q (Sheet A)) (a b c : A) :
    ∃ v : ℕ → Twins (Ink K (Glyph Q (Sheet A))), Computable (stream al v) ∧
      ∀ n, (fun i => language al (v n i)) =
        loaded_SignedInk K M (loaded M (a :: b :: List.replicate n c)) (n+2) := by
  let _ : Listable Q := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  let _ : Listable A := ⟨⟨Finset.univ.toList,by simp,inferInstance⟩⟩
  obtain ⟨k,u,w⟩ := ink_seed_code K al M a b c
  let L := fun n => loaded_SignedInk K M (loaded M (a :: b :: List.replicate n c)) (n+2)
  have h (i : Bool) : ∃ f : ℕ → ℕ, Computable f ∧ ∀ n,
      (∃ t, readNumber al (f n) = some t) ∧ meaningOf al (f n) = L n i := by
    obtain ⟨g,j,y⟩ := sign_codes K al M i
    exact ⟨_,j.comp u,fun n => y (k n) _ _ (w n)⟩
  obtain ⟨v,d,s⟩ := decode_twins al L h
  exact ⟨v,d,fun n => funext (s n)⟩

theorem trace_small {V : Bool → Tree A → Prop} (v : ∀ i, Presentation (V i)) (i : Bool) :
    Recognizes coPair ((evidenceSystem v).correct i) := by
  let _ := enumerated (v i).states
  let a : Pair coPair true := ⟨⟨0,by decide⟩,⟨1,by decide⟩,by decide,rfl⟩
  let row := fun t : Evidence v => unpackRow (t.2 i)
  let T := traceTest (v i).test Prod.fst row a
  have h : Recognizes coPair (Accept T none) :=
    ⟨_,inferInstance,T,none,fun _ => Iff.rfl⟩
  exact iff_language (inter (root_letter coPair (fun d => (row d (v i).start).1)) h)
    (fun _ => ⟨fun e => check_trace (a := a) (B := (v i).test) (row := row)
      (letter := Prod.fst) rfl e.1 e.2,fun e => ⟨e.1,build_trace e⟩⟩)

end Cost
end Index
