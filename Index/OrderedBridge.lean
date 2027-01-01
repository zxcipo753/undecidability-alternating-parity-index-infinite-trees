module
public import Index.OrderedTrace
public import Index.OrderedSections
public import Index.FrameReduction
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

open SyntaxCode Effective Compile

variable {T : Type} {L : Bool → Band} {S : Bool → Type}

theorem gap_bridge [Fintype T] [Fintype Q] [∀ i, Fintype (S i)]
    (width : 3 ≤ J.width) (lt : J.width < G.width)
    (sameK : K = up G) (P : ℕ → Prop)
    (U : Test J (Ink K T) Q) (r : Q) (ord : OrderedTest below U)
    (B : ∀ i, Test (L i) (Annotated K T) (S i)) (q : ∀ i, S i)
    (V : ℕ → Bool → Page K T → Prop) (h : Witnesses B q V)
    (nm : ∀ n, NoMeet (Accept U r) (V n)) (sub : ∀ n i x, V n i x → Accept U r x)
    (test : OrderedLanguage below K (Accept U r))
    (yes : ∀ n, P n → boxFamily U r (V n))
    (bad : ∀ n, ¬ P n → ¬ ∃ Y, (∀ i, OrderedLanguage below K (Y i)) ∧ Covers (Accept U r) (V n) Y) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, ∃ a : Mu J Unit Bool Empty,
      number listBool (· ≤ ·) a = f n ∧ a.ranked Empty.elim ∧ Bounds G (P n) a := by
  have lk : J.width < K.width := by rw [sameK]; exact lt
  let E : Alphabet (Letter (up K)) := ⟨Finset.univ.toList,(false,pad (up K)),by simp⟩
  let al : Listing (Letter (up K) × Bool) := ⟨Finset.univ.toList,by simp,inferInstance⟩
  have high : 3 ≤ K.width := by omega
  obtain ⟨t,g,ok⟩ := presentation U r B q al high width ord h nm
  obtain ⟨p,j,game⟩ := selector_game (lk)
  let out := fun n => select p (t n)
  have d := select_number al p (t := t) g
  have z := (serial_output_rec E al listBool (· ≤ ·) J).to_comp.comp d
  refine ⟨fun n => serialOutput E al listBool (· ≤ ·) J (relNum al Empty.elim (out n)),z,?_⟩
  intro n
  have rank : (out n).ranked Empty.elim := ⟨⟨trivial,j.1⟩,trivial,(ok n).1⟩
  have ranked := (unlabel_ranked E (out n)).mpr rank
  refine ⟨unlabel E (out n),(serial_output_exact E al listBool (· ≤ ·) (out n)).symm,ranked,?_⟩
  apply bounds lt ranked
  · obtain ⟨s⟩ := room_palette lt
    obtain ⟨m,y,w⟩ := upper U r B q al lt sameK width ord h nm n
    exact fun _ => positive_upper E p (t n) s j y (fun X M e x =>
      (w X M e x).trans ((ok n).2 X M e x).symm)
  · intro y fin
    have v := yes n y
    obtain ⟨m,b',w⟩ := covered U r B q al high width ord h nm n v
    exact positive_upper E p (t n) (SerialProof.same J) j b' (fun X M e x =>
      (w X M e x).trans ((ok n).2 X M e x).symm)
  · exact fun _ => ordinary_lower E p (t n) rank game
  · intro no fin pos
    rw [← sameK] at pos
    have lower := positive_lower (K := K) (fin := fin) E p (t n) rank (fun x =>
      ((ok n).2 Addr (treeSystem x).frame tree_serial []).trans (recover U r B q h n x)) pos
    let C := timedCert B q h n
    let ls : List (Cost.Port K T (Ledger K T L S)) := Finset.univ.toList
    exact below_list C ls (loc K T (Ledger K T L S)) (fun i t => at_probe i ls t)
      (fun i => Finset.mem_toList.mpr (Finset.mem_univ _)) (sub n) (nm n) test (bad n no) lower

end OrderedGraph
end Index


