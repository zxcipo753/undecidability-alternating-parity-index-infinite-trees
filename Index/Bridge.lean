module
public import Index.Boolean
@[expose] public section
namespace Index
open Mark
variable {J K : Band} {A D : Type}

def Suitable (read : Board J → Value) (L : Request → Board J → Prop) :=
  ∀ t m, read t = .letter m → Table m (flags (fun i => L i t))

def signals (L : Request → Board J → Prop) (t : Board J) : Tree Flags :=
  fun u => flags (sample L t u).2

theorem implement_recolored {read : Board J → Value} (width : 3 ≤ J.width)
    (f : Color J → Color K) (eq : ∀ {A Q : Type} (B : Test J A Q) (q : Q) t,
      Accept (widen B f) q t ↔ Accept B q t)
    (bottom : Recognizes K (fun t => read t ≠ .bottom))
    (top : Recognizes K (fun t => read t = .top))
    {L : Request → Board J → Prop} (tests : ∀ i, Recognizes K (L i)) (valid : Suitable read L) :
    Recognizes K (total read) := by
  obtain ⟨Q,fin,B,q,query,h⟩ := forecasts J width
  let H := pull (widen B f) (fun s : Signals (Letter J) Request => (s.1,flags s.2))
  have mono : MonotoneInput H := by
    intro r x p z P m
    exact query r x (flags p) (flags z) _ ⟨m _,fun _ => m _,fun _ => m _⟩
  have sim := compile_queries mono q tests
  let N := fun t : Board J => ∀ u, (skeleton t u).1 = false → read (subtree t (true::slot u)) ≠ .bottom
  let T := fun t : Board J => ∃ u, (skeleton t u).1 = false ∧ read (subtree t (true::slot u)) = .top
  have n : Recognizes K N := all_queries
    (K := fun _ : Unit => fun t => read t ≠ .bottom) (fun _ => bottom)
    (fun x => x.1.1 = false → x.2 ()) (fun _ _ _ m p l => m _ (p l))
  have t : Recognizes K T := some_queries
    (K := fun _ : Unit => fun t => read t = .top) (fun _ => top)
    (fun x => x.1.1 = false ∧ x.2 ()) (fun _ _ _ m p => ⟨p.1,m _ p.2⟩)
  apply iff_language (inter n (union_test t sim))
  intro x
  let v := fun u => read (subtree x (true::slot u))
  change (N x ∧ (T x ∨ Accept H q (sample L x))) ↔
    (N x ∧ (T x ∨ F (skeleton x) (fun u => ordinary (v u))))
  by_cases bx : N x
  · by_cases tx : T x
    · simp [tx]
    have table : Valid (skeleton x) (fun u => ordinary (v u)) (signals L x) := by
      intro u p
      have exactLetter : v u = .letter (ordinary (v u)) := by
        cases e : v u with
        | bottom => exact False.elim (bx u p e)
        | top => exact False.elim (tx ⟨u,p,e⟩)
        | letter => rfl
      exact valid _ _ exactLetter
    simp only [tx,false_or]
    exact and_congr_right (fun _ =>
      (eq B q (readFlags (skeleton x) (signals L x))).trans (h _ _ _ table))
  · simp [bx]

theorem implement_total {read : Board J → Value} (width : 3 ≤ J.width)
    (f : Color J → Color K) (eq : ∀ c, color K (f c) = color J c)
    (bottom : Recognizes K (fun t => read t ≠ .bottom))
    (top : Recognizes K (fun t => read t = .top))
    {L : Request → Board J → Prop} (tests : ∀ i, Recognizes K (L i)) (valid : Suitable read L) :
    Recognizes K (total read) := by
  exact implement_recolored width f (fun B q t => by unfold Accept; rw [widen_run B f eq])
    bottom top tests valid

def standard : Value → Flags
  | .letter free => ⟨False,fun _ => False,fun _ => True⟩
  | .letter stop => ⟨True,fun _ => False,fun _ => False⟩
  | .letter (force i) => ⟨True,(· = i),(· = i)⟩
  | _ => ⟨False,fun _ => False,fun _ => False⟩

theorem standard_suitable (read : Board J → Value) :
    Suitable read (fun i t => ask (standard (read t)) i) := by
  intro t m e
  simp only [e]
  cases m <;> simp [Table,standard,ask,flags,eq_comm]

variable [Fintype A] [Fintype D] {U : Tree A → Prop} {V : Bool → Tree A → Prop}
  {C : Certificates A D V}

theorem total_wider (width : 3 ≤ J.width) (test : Recognizes J U)
    (ok : ∀ i, Recognizes J (C.correct i)) :
    Recognizes (larger J) (total (J := J) (decoder U C)) := by
  obtain ⟨n,t⟩ := exception_tests test ok
  apply implement_total width (keep J) (fun _ => rfl) (enlarge n) (enlarge t) _
    (standard_suitable _)
  intro i
  exact (boolean_bound (decoder_circuit test ok (fun x => ask (standard x) i))).1

theorem total_iff (width : 3 ≤ J.width) (test : Recognizes J U)
    (ok : ∀ i, Recognizes J (C.correct i)) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) :
    Recognizes J (total (J := J) (decoder U C)) ↔ Feasible J U V := by
  refine ⟨extract_cover C sub dis test,?_⟩
  intro cover
  obtain ⟨n,t⟩ := exception_tests test ok
  obtain ⟨L,h,z⟩ := side_tests test ok dis cover
  exact implement_total width id (fun _ => rfl) n t h z

-- Existence and semantic correctness of the decoder, including the proof
-- for every finite family on the original, unmarked binary trees.
theorem comparisons (width : 3 ≤ J.width) (test : Recognizes J U)
    (reg : ∀ i, Regular (V i)) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) :
    ∃ read : Board J → Value,
      (∀ v, Recognizes (larger J) (fun t => read t = v)) ∧
      Recognizes J (fun t => read t ≠ .bottom) ∧ Recognizes J (fun t => read t = .top) ∧
      (Feasible J U V → ∃ L, (∀ i, Recognizes J (L i)) ∧ Suitable read L) ∧
      (¬ Feasible J U V → ∀ (I : Type) [Fintype I] (S : I → Type) [∀ i, Fintype (S i)]
        (B : ∀ i, Machine J (S i)),
        ∃ s : Mark → Board J, (∀ m, read (s m) = .letter m) ∧
          ∀ m, Lower m → ∀ i j q, Accept (B j) q (s m) → Accept (B j) q (s (force i))) := by
  obtain ⟨D,fin,C,h⟩ := checked_certificates width reg
  have p := exception_tests test h
  exact ⟨decoder U C,fun v => (boolean_bound (decoder_circuit test h (· = v))).1,
    p.1,p.2,side_tests test h dis,fun no _ _ _ _ => four_sides C sub dis test no⟩

theorem cover_to_index (width : 3 ≤ J.width) (test : Recognizes J U)
    (reg : ∀ i, Regular (V i)) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) :
    ∃ L : Board J → Prop, Recognizes (larger J) L ∧ (Recognizes J L ↔ Feasible J U V) := by
  obtain ⟨D,fin,C,h⟩ := checked_certificates width reg
  exact ⟨_,total_wider width test h,total_iff width test h sub dis⟩

end Index
