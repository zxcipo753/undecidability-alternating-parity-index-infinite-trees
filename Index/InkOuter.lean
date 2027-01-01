module
public import Index.InkCompare
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

theorem output_control (width : 3 ≤ J.width) (d : ℕ → RawTriple) (r : ℕ → View J → Report)
    (goodReports : ∀ n t, GoodReport (r n t))
    (base : Family d (labelView J) J (fun n t => (r n t).baseOK))
    (check : Family d (labelView J) J (fun n t => (r n t).checks))
    (miss : ∀ i, Family d (labelView J) J (fun n t => (r n t).miss i)) :
    Family d (labelView J) (larger J) (fun n => playOn (r n)) := by
  have bottom := (base.join check).congr
    (N := fun n t => reply (r n t) ≠ .bottom) (fun n t => (extremes _).1.symm)
  have top := (base.meet (check.meet ((miss false).meet (miss true)))).congr
    (N := fun n t => reply (r n t) = .top) (fun n t => (extremes _).2.symm)
  have queries (i : Request) : Family d (labelView J) J (fun n t => rawFlags (r n t) i) := by
    cases i with
    | cert => exact check
    | hard b => exact base.meet (check.meet (miss (!b)))
    | predict => exact base
  have ha := letter_inj (listPair (boards J) listBool)
  let get : Letter J × Bool → Letter J := Prod.fst
  let a := evenPair J width
  let s := firstSpan J
  let pn := fun z : Signals (Letter J × Bool) Unit => (get z.1).1 = false → z.2 ()
  let pt := fun z : Signals (Letter J × Bool) Unit => (get z.1).1 = false ∧ z.2 ()
  have mn : MonotoneInput (everywhere J pn) := fun _ _ _ _ _ m h => ⟨fun e => m _ (h.1 e),h.2⟩
  have mt : MonotoneInput (somewhere J pt) := fun _ _ _ _ _ m =>
    Or.imp (fun h => ⟨h.1,m _ h.2⟩) id
  have n := fixed_wire (R := fun c _ t => reply (r c t) ≠ .bottom) ha listUnit () mn
    (fun _ => bottom)
  have t := fixed_wire (R := fun c _ t => reply (r c t) = .top) ha listUnit () mt
    (fun _ => top)
  let view := fun z : Signals (Letter J × Bool) Request => (get z.1,z.2)
  let B := pull (guard a) view
  let D := pull (play s) view
  have mb : MonotoneInput B := fun q x v l P => guard_mono a q (get x) v l P
  have md : MonotoneInput D := fun _ _ _ _ _ m => allow_mono m (fun _ => id)
  have path := fixed_wire (R := (fun n j t => rawFlags (r n t) j)) ha requestList none mb queries
  have game := fixed_wire (R := (fun n j t => rawFlags (r n t) j)) ha requestList () md (fun i => (queries i).wider)
  apply (n.wider.meet (t.wider.join (path.wider.meet game))).congr
  intro c y
  rw [all_exact,some_exact]
  let sides := fun u => r c (subtree y (true::slot u))
  let L := (fun n j t => rawFlags (r n t) j) c
  have dis := fun u => goodReports c (subtree y (true::slot u))
  let v := reply ∘ sides
  let f := ordinary ∘ v
  let g := skeleton (get ∘ y)
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  change (N ∧ (P ∨ Accept B none (sample L y) ∧ Accept D () (sample L y))) ↔
    (N ∧ (P ∨ F g f))
  refine and_congr_right (fun h => ?_)
  by_cases z : P
  · exact iff_of_true (.inl z) (.inl z)
  simp only [z,false_or]
  have ans : ∀ u, (g u).1 = false → reply (sides u) = .letter (f u) := by
    intro u e
    change v u = .letter (ordinary (v u))
    cases k : v u with
    | bottom => exact False.elim (h u e k)
    | top => exact False.elim (z ⟨u,e,k⟩)
    | letter => rfl
  have good : Valid g f (fun u => adjusted (sample L y u).2) :=
    fun u h => (direct_table (dis u) (ans u h)).1
  refine and_congr (path_test (even_adjacent width) good) ?_
  apply embed (mod_bound g f) (fun u => (u,())) (fun _ _ h => congrArg Prod.fst h) _ []
  intro u Y
  change legal (g u).1 (f u) (fun i => Y (priority g u) (i::u,())) ↔
    allow (g u).1 (rawFlags (sides u)) (fun i => Y (color (larger J) (s.high (g u).2)) (i::u,()))
  rw [s.exactColor]
  cases h : (g u).1
  · exact ((direct_table (dis u) (ans u h)).2 _).symm
  · rfl



variable (al : Listing (Ink K X)) (bl : Listing (Base K X)) (v : ℕ → Twins (Ink K X))

noncomputable def selected (J : Band) (U : Page K X → Prop) (n : ℕ) :=
  selectRoots (codedBit (playOn (reading (address al bl v n) (attest al v n) U))) (positiveGame J)

theorem selected_ready [Fintype X] (width : 3 ≤ K.width) (lt : J.width < K.width)
    {U : Page K X → Prop} (test : OrderedLanguage below K U)
    (nm : ∀ n, NoMeet U (fun i => language al (v n i))) :
    Family (stream al v) (letterId listBool) (larger K) (selected al bl v J U) := by
  obtain ⟨f,w⟩ := connected al bl v
  let r := fun n => reading (address al bl v n) (attest al v n) U
  have m := output_control width (stream al v) r (fun n _ => reports_good _ (nm n) _)
    (record_ready al bl v w test) (tracks_ready al bl v w width) (differs_ready al bl v w)
  have k := m.coded (boards K)
  have g := fixed_family (stream al v) (letter_inj listBool)
    (enlarge (fewer (count_bound (ordered_forget (letter_order.mpr (game_positive J)))) lt))
  have a := fixed_family (stream al v) (letter_inj listBool)
    (root_letter (larger K) (· = true))
  have b := fixed_family (stream al v) (letter_inj listBool)
    (fixed_language (pathCode (larger K) [true] true))
  exact (a.meet k.left).join (b.meet g.left)

end Cost
end Index
