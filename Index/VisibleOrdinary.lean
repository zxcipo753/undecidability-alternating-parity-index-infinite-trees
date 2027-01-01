module
public import Index.VisibleChecks
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A D : Type} [Fintype A] [Fintype D] {U : Tree A → Prop}
  {V : Bool → Tree A → Prop} {C : Certificates A D V}

theorem ordinary_tests (test : Recognizes J U) (ok : ∀ i, Recognizes J (C.correct i))
    (bad : ∀ i, Recognizes J (fun t => ¬ C.correct i t)) (r : Request) :
    Recognizes J (fun t : View J => let s := innerSide A D t
      Clash s ∨ ask (ordinaryFlags U C s) r) := by
  cases r with
  | cert => exact reveal (cert_test ok)
  | hard i => exact reveal (protected_and (base_test test)
      (protected_and (cert_test ok) (mismatch_test J C (!i))))
  | predict i =>
    exact iff_language (inter (reveal (base_test (D := D) test))
      (union_test (absent_certificate bad) (reveal (mismatch_test J C (!i))))) (fun t => by
        simp only [ask,ordinaryFlags]; tauto)

omit [Fintype A] in
theorem ordered_forget {R : A → A → Prop} {L : Tree A → Prop}
    (test : OrderedLanguage R J L) : Recognizes J L := by
  obtain ⟨Q,f,B,q,_,e⟩ := test
  exact ⟨Q,f,B,q,e⟩

theorem exposed_ordinary (width : 3 ≤ J.width) (test : Recognizes J U)
    (ok : ∀ i, Recognizes J (C.correct i)) (bad : ∀ i, Recognizes J (fun t => ¬ C.correct i t))
    (dis : ∀ x, V false x → ¬ V true x) :
    Recognizes J (exposed (J := J) U C) := by
  let read := fun t : View J => decode U C (innerSide A D t)
  let L := fun i (t : View J) => let s := innerSide A D t
    Clash s ∨ ask (ordinaryFlags U C s) i
  have tests : ∀ i, Recognizes J (L i) := ordinary_tests test ok bad
  have valid : ∀ t m, read t = .letter m → Table m (flags (fun i => L i t)) := by
    intro t m e
    have n : ¬ Clash (innerSide A D t) := by intro l; simp [read,decode,l] at e
    simp only [L,n,false_or]
    exact ordinary_table dis _ _ e
  obtain ⟨bot,top⟩ := exception_tests test ok
  have n := all_queries (K := fun _ : Unit => fun t : View J => read t ≠ .bottom)
    (fun _ => ordered_forget (visible_check (P := fun s => decode U C s ≠ .bottom) bot))
    (fun x => x.1.1.1 = false → x.2 ()) (fun _ _ _ m p l => m _ (p l))
  have t := some_queries (K := fun _ : Unit => fun t : View J => read t = .top)
    (fun _ => ordered_forget (visible_check (P := fun s => decode U C s = .top) top))
    (fun x => x.1.1.1 = false ∧ x.2 ()) (fun _ _ _ m p => ⟨p.1,m _ p.2⟩)
  obtain ⟨Q,f,B,q,query,h⟩ := forecasts J width
  let T := pull B (fun s : Signals (Letter J × Bool) Request => (s.1.1,flags s.2))
  have mono : MonotoneInput T := fun r x p z P m =>
    query r x.1 (flags p) (flags z) _ ⟨m _,fun _ => m _,fun _ => m _⟩
  apply iff_language (inter n (union_test t (compile_queries mono q tests)))
  intro x
  let v := fun u => read (subtree x (true::slot u))
  let g := skeleton (Prod.fst ∘ x)
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  have eq : v = decode U C ∘ querySide A D (Prod.snd ∘ x) := by
    funext u
    exact congrArg (decode U C) (side_address x u)
  unfold exposed
  rw [← eq]
  change (N ∧ (P ∨ Accept T q (sample L x))) ↔ (N ∧ (P ∨ F g (fun u => ordinary (v u))))
  refine and_congr_right (fun y => ?_)
  by_cases z : P
  · exact iff_of_true (.inl z) (.inl z)
  simp only [z,false_or]
  apply h g (fun u => ordinary (v u)) (fun u => flags (sample L x u).2)
  intro u a
  have e : v u = .letter (ordinary (v u)) := by
    cases k : v u with
    | bottom => exact False.elim (y u a k)
    | top => exact False.elim (z ⟨u,a,k⟩)
    | letter => rfl
  exact valid _ _ e

theorem positive_machine {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) :
    ∃ H : Tree Bool → Prop, Recognizes J H ∧
      (∀ s t, (∀ u, s u = true → t u = true) → H s → H t) ∧
      (PositiveLetter J H ↔ Halts M) := by
  obtain ⟨Y,fin,E,ok,bad⟩ := both_certificates width (signed_regular J M)
  exact ⟨_,coded_ordinary (exposed_ordinary width (prescribed_test width M) ok bad
    (forced_disjoint J M)),positive_machine_iff width M E ok⟩

end Index
