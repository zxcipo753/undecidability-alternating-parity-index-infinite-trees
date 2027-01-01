module
public import Index.Addressed
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable {I : Type} {κ : I → X}

theorem Family.coded [Fintype A] {ac : A × Bool → ℕ} (al : Listing A)
    {H : I → Tree (A × Bool) → Prop} (h : Family κ ac J H) :
    Family κ (letterId listBool) J (fun i => codedBit (H i)) := by
  let K := fun j : A => fun t : Tree Bool => t (place j) = true
  have ok : ∀ j, OrderedLanguage (· = ·) J (K j) :=
    fun j => ordered_address (· = ·) J (· = true) (by rintro _ _ rfl; exact id) (place j)
  have all := ordered_all ok (fun v => ∃ a, v a) (fun _ _ m ⟨a,t⟩ => ⟨a,m _ t⟩)
  have clash := ordered_some ok (fun v => ∃ a b, v a ∧ v b ∧ a ≠ b)
    (fun _ _ m ⟨a,b,r,s,n⟩ => ⟨a,b,m _ r,m _ s,n⟩)
  let R := fun (z : Signals Bool A) (b : A × Bool) => z.2 b.1 ∧ b.2 = z.1
  let m := mix (letterId listBool) (letterId al) al
  have k (j : A) : Family κ (letterId listBool) J (fun _ => K j) :=
    fixed_family κ (letter_inj _) (ordered_forget (ok j))
  obtain ⟨f,v⟩ := branches (R := fun _ => K) al k
  obtain ⟨d,w⟩ := h
  obtain ⟨a,u⟩ := fixed_family κ (letter_inj listBool) (ordered_forget all)
  obtain ⟨b,g⟩ := fixed_family κ (letter_inj listBool) (ordered_forget clash)
  let D := wire (fun _ => alphabet al) (.const _) (relabelD d m ac R) f
  refine ⟨pairD a (pairD b D true) false,fun i => ?_⟩
  obtain ⟨S,B,q,s,r,e⟩ := w i
  have pos : MonotoneInput (relabel R B) :=
    fun _ _ _ _ _ le ⟨z,⟨t,l⟩,p⟩ => ⟨z,⟨le _ t,l⟩,p⟩
  have j := wire_exact (hl := Primrec.const (α := X) (alphabet al)) (letter_inj al) rfl pos
    (relabel_exact (mix_inj (letter_inj listBool) (letter_inj al) al) R r) (v i)
  apply ((u i).meet ((g i).join j)).congr
  intro t
  let P : Bits A := fun u => (sample K t u).2
  change ((∀ u, ∃ a, P u a) ∧ (Collision P ∨ Accept (relabel R B) q (sample K t))) ↔
    ((∀ u, ∃ a, P u a) ∧ (Collision P ∨ ∃ x : Tree A, Full P x ∧ H i (fun u => (x u,t (slot u)))))
  refine and_congr_right (fun cover => ?_)
  by_cases n : Collision P
  · exact iff_of_true (.inl n) (.inl n)
  simp only [n,false_or]
  have sim : ∀ x, Full P x → (Accept (relabel R B) q (sample K t) ↔
      H i (fun u => (x u,t (slot u)))) := by
    intro x w
    rw [← e]
    apply embed (run_bound B _) id Function.injective_id _ ([],q)
    intro z Y
    constructor
    · exact fun p => ⟨(x z.1,t (slot z.1)),⟨w z.1,rfl⟩,p⟩
    · rintro ⟨⟨j,b⟩,⟨l,hb⟩,p⟩
      have a := (unique_track n w z.1 j).mp l
      change b = t (slot z.1) at hb
      subst b j
      exact p
  constructor
  · choose x w using cover
    exact fun r => ⟨x,w,(sim x w).mp r⟩
  · exact fun ⟨x,w,r⟩ => (sim x w).mpr r


def location (c : Instance J) (i : Channel c) := false ::
  List.replicate (watchAt J (data c,portsId c i)) true

def shown (J : Band) : Interface J (Letter J × Bool) :=
  fun c i t => (t (location c i)).2 = true

noncomputable def viewLang (c : Instance J) := outer Prod.fst (shown J) c

theorem read_mark (c : Instance J) (i : Channel c) (t : Board J) :
    subtree t (location c i) = probe i (channels c).states t := by
  dsimp only [location,watchAt,data]
  rw [slots_eq]
  exact path_probe (slot_inj _ _) _ _ ((channels c).all _) _

theorem shown_exact (c : Instance J) (t : Board J) :
    viewLang c (visible W t) ↔ combined (U c) (views (boards J) c.v) t := by
  have e (u : Addr) :
      localSide (shown J) c (subtree (visible W t) (true::slot u)) =
      listedSide (channels c) (subtree t (true::slot u)) := by
    have eq (v : Addr) (i : Channel c) :
        (sample (shown J c) (subtree (visible W t) (true::slot u)) v).2 i ↔
        (sample (hidden J c) (subtree t (true::slot u)) v).2 i := by
      change decide (W (subtree t _)) = true ↔ W (probe i (channels c).states _)
      rw [decide_eq_true_eq,← read_mark c i]
      simp only [descend_twice,List.append_assoc]
    unfold localSide listedSide
    congr 1
    · funext v a; exact propext (eq v (.inl a))
    · funext j v z; exact propext (eq v (.inr (j,z)))
  unfold viewLang outer response
  simp only [e]
  rfl

noncomputable def hardBit (c : Instance J) := selectRoots (codedBit (viewLang c)) (positiveGame J)

theorem visible_ready (width : 3 ≤ J.width) :
    Family data (letterId listBool) (larger J) (hardBit (J := J)) := by
  let al := listPair (boards J) listBool
  obtain ⟨f,h⟩ := wire_sensors J (letter_inj al)
    (root_letter J (fun z : Letter J × Bool => z.2 = true))
  have w : Wired f (letterId al) (shown J) := h
  have k := (outer_ready width (letter_inj al) Prod.fst w).coded (boards J)
  have g := fixed_family (data (J := J)) (letter_inj listBool)
    (ordered_forget (ordered_widen (letter_order.mpr (game_positive J))))
  have a := fixed_family (data (J := J)) (letter_inj listBool)
    (root_letter (larger J) (· = true))
  have b := fixed_family (data (J := J)) (letter_inj listBool)
    (fixed_language (pathCode (larger J) [true] true))
  exact (a.meet k.left).join (b.meet g.left)
end Uniform
end Effective
end Index
