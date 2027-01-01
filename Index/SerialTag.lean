module
public import Index.SerialMarker
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open Effective
variable {D : Type}

def tagged (L : Board J → Prop) (t : Board J) :=
  if (t []).1 then W (J := J) (subtree t [false]) else L (subtree t [false])

theorem tag_sections {L : Board J → Prop} (h : Recognizes K (tagged (J := J) L)) :
    Recognizes K L ∧ Recognizes K (fun t : Board J => W t) := by
  obtain ⟨Q,fin,B,q,e⟩ := h
  have v : ∀ b : Bool, Recognizes K (if b then (fun t : Board J => W t) else L) := by
    intro b
    obtain ⟨C,c⟩ := section_bound B q (b,base J) (fun _ => True)
    refine ⟨_,inferInstanceAs (Fintype (Option Q)),C,none,fun x => ?_⟩
    have step : ∀ y, Accept B q (joinAt (b,base J) x y) ↔
        (if b then (fun t : Board J => W t) else L) x := by
      intro y
      rw [e,tagged,join_children]
      change (if b then W x else L x) ↔ _
      cases b <;> rfl
    rw [c]
    exact ⟨fun ⟨y,_,t⟩ => (step y).mp t,fun t => ⟨x,trivial,(step x).mpr t⟩⟩
  exact ⟨v false,v true⟩

def combine (m p : Ground J K) : Ground J K :=
  .disj (.conj (.atom (fun z => z.1.1)) (.dia false m))
    (.conj (.atom (fun z => !z.1.1)) (.dia false p))

theorem combine_rank {m p : Ground J K} (n : m.ranked Empty.elim) (r : p.ranked Empty.elim) :
    (combine m p).ranked Empty.elim := ⟨⟨trivial,n⟩,trivial,r⟩

noncomputable def attachGame (M : Frame Bool (Bare J) X) (x : X) (P : X → Prop) :=
  ∃ y, M.edge false x y ∧ if (M.label x).1.1 then beacon M y = true else P y

theorem combine_meaning {m p : Ground J K} (M : Frame Bool (Bare J) X)
    (v : ∀ x, interp M m Empty.elim x ↔ beacon M x = true)
    (P : X → Prop) (e : ∀ y, interp M p Empty.elim y ↔ P y) (x : X) :
    interp M (combine m p) Empty.elim x ↔ attachGame M x P := by
  change (((M.label x).1.1 = true ∧ ∃ y, M.edge false x y ∧ interp M m Empty.elim y) ∨
    ((!(M.label x).1.1) = true ∧ ∃ y, M.edge false x y ∧ interp M p Empty.elim y)) ↔ _
  unfold attachGame
  cases (M.label x).1.1 <;> simp [v,e]

theorem plain_sub (p : Ground J K) (t : Board J) (u : Addr) :
    interp (plain t).frame p Empty.elim u ↔ interp (plain (subtree t u)).frame p Empty.elim [] := by
  have h : Bisim (plain (subtree t u)).frame (plain t).frame (fun i y => i ++ u = y) := by
    constructor
    · rintro i _ rfl; rfl
    · rintro i _ rfl d _ rfl; exact ⟨_,rfl,rfl⟩
    · rintro i _ rfl d _ rfl; exact ⟨_,rfl,rfl⟩
  exact (bisim_closed h p (x := []) rfl).symm

theorem tag_plain {m p : Ground J K} (v : ∀ t x,
    interp (plain t).frame m Empty.elim x ↔ beacon (plain t).frame x = true)
    (L : Board J → Prop) (eq : ∀ t, interp (plain t).frame p Empty.elim [] ↔ L t)
    (t : Board J) : interp (plain t).frame (combine m p) Empty.elim [] ↔ tagged (J := J) L t := by
  rw [combine_meaning _ (v t) (fun y => L (subtree t y))
    (fun y => (plain_sub p t y).trans (eq _))]
  change (∃ y, y = [false] ∧ if (t []).1 then beacon (plain t).frame y = true
    else L (subtree t y)) ↔ _
  simp [beacon_tree,tagged]

def admitsBlank (K : Band) (fin : Bool) (p : Mu J Unit Unit Empty) :=
  ∃ q : Mu K Unit Unit Empty, q.ranked Empty.elim ∧ FrameEquivalent false fin q p

def minimumBlank (n : ℕ) (fin : Bool) (p : Mu J Unit Unit Empty) :=
  (∃ K, K.width = n ∧ admitsBlank K fin p) ∧ ∀ K, K.width < n → ¬ admitsBlank K fin p

theorem blank_tag {I : Band} {L : Board J → Prop} (E : Alphabet (Letter J))
    (p : Mu I Unit Unit Empty) (n : p.ranked Empty.elim)
    (trace : ∀ t : Board J, frameTrace E () p (fun u => (t u,())) ↔ tagged (J := J) L t)
    {fin : Bool} (h : admitsBlank K fin p) :
    Recognizes K (tagged (J := J) L) := by
  obtain ⟨q,k,v⟩ := h
  have g := (decides_equivalence listUnit k n false false).mp
    ((decides_equivalence listUnit k n false fin).mpr v)
  obtain ⟨Y,f,B,r,w⟩ := frame_pull E () q k
  exact ⟨_,f,pull B (fun a => (a,())),r,fun t => (w (fun i => (t i,()))).trans
    ((g _ (encodeFrame E (plain t) ()) (by simp [InClass]) (original E [])).trans (trace t))⟩

theorem blank_lower {I : Band} {L : Board J → Prop} (E : Alphabet (Letter J))
    (p : Mu I Unit Unit Empty) (n : p.ranked Empty.elim)
    (trace : ∀ t : Board J, frameTrace E () p (fun u => (t u,())) ↔ tagged (J := J) L t)
    {fin : Bool} (h : admitsBlank K fin p) :
    Recognizes K L ∧ Recognizes K (fun t : Board J => W t) :=
  tag_sections (blank_tag E p n trace h)

theorem blank_least {L : Board J → Prop} (E : Alphabet (Letter J))
    (p : Mu (larger J) Unit Unit Empty) (n : p.ranked Empty.elim)
    (trace : ∀ t : Board J, frameTrace E () p (fun u => (t u,())) ↔ tagged (J := J) L t)
    (fin : Bool) :
    (admitsBlank J fin p → minimumBlank J.width fin p) ∧
    (¬ Recognizes J L → minimumBlank (J.width+1) fin p) ∧
    ¬ admitsBlank (up J) fin p := by
  have lower (I : Band) (h : admitsBlank I fin p) := blank_lower E p n trace h
  have small : ∀ I : Band, I.width < J.width → ¬ admitsBlank I fin p :=
    fun _ lt h => shift_exclusion J (fewer (count_bound (lower _ h).2) lt)
  refine ⟨fun h => ⟨⟨J,rfl,h⟩,small⟩,?_,fun h => shift_exclusion J (lower _ h).2⟩
  intro neg
  refine ⟨⟨larger J,rfl,p,n,fun _ _ _ _ => Iff.rfl⟩,?_⟩
  intro I lt h
  rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with e|u
  · have z := count_bound (blank_tag E p n trace h)
    rw [e] at z
    rcases either_band z with l|l
    · exact neg (tag_sections l).1
    · exact shift_exclusion J (tag_sections (J := J) l).2
  · exact small I u h

end SerialProof
end Index
