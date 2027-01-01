module
public import Index.OrderedRows
public import Index.ClockSigns
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
open Effective
def panels (J : Band) (W : Type) : Test (room J) (Annotated J W) PanelSeat where
  delta r a P := match r with
    | .inl v =>
      let b := EvenP (color J (castGame a.1).2)
      if (castGame a.1).1 then P (false,evalState _ ⟨(b,v),()⟩,base (room J))
      else if b then P (false,.inl (!v),base (room J))
      else P (false,.inr (.inl ⟨v,()⟩),base (room J))
    | .inr (.inl x) => permitted a.2 x.1
    | .inr (.inr (.inl y)) =>
      ∃ i, P (true,.inl i,base (room J)) ∧ (unitTest J y.1).delta y.2 (castGame a.1,i)
        (fun z => P (false,.inr (.inr (.inr (z.1,⟨y.1,z.2.1⟩))),z.2.2))
    | .inr (.inr (.inr (d,y))) => P (d,evalState _ y,base (room J))
  mono r a _ _ h := by
    rcases r with v | (x | (y | ⟨d,y⟩))
    · dsimp only
      split
      · exact h _
      · split <;> exact h _
    · exact id
    · exact fun ⟨i,l,e⟩ => ⟨i,h _ l,(unitTest J y.1).mono _ _ _ _ (fun _ => h _) e⟩
    · exact h _

theorem panel_mono (t : Page J W) {p r : Tree Claims} (h : ∀ u j, p u j → r u j) (i : Bool) :
    Accept (panels J W) (.inl i) (fun u => (t u,r u)) →
    Accept (panels J W) (.inl i) (fun u => (t u,p u)) := by
  apply increasing
  rintro ⟨u,_|(_|(_|⟨_,_⟩))⟩ P w
  · exact w
  · exact ⟨fun z => w.1 (Or.imp (h _ _) (h _ _) z),fun z => w.2 (h _ _ z)⟩
  · exact w
  · exact w

variable {Y : Bool → Type}

def plugPanelSeat (q : ∀ i, Y i) : PanelSeat → EvalState Y (fun _ => Unit)
  | .inl i => .inl i
  | .inr (.inl v) => .inr (.inl ⟨v.1,q v.1⟩)
  | .inr (.inr z) => .inr (.inr z)

theorem panel_exact (B : ∀ i, Test (room J) (Ink J W) (Y i)) (q : ∀ i, Y i)
    (t : Page J W) (p : Tree Claims)
    (h : ∀ u i, Accept (B i) (q i) (subtree t u) ↔ permitted (p u) i) (i : Bool) :
    Accept (Cost.evalTest B q (unitTest J) (fun _ => ())) (.inl i) t ↔
      Accept (panels J W) (.inl i) (fun u => (t u,p u)) := by
  let H := run (Cost.evalTest B q (unitTest J) (fun _ => ())) t
  let G := run (panels J W) (fun u => (t u,p u))
  let f := fun z : Pos PanelSeat => (z.1,plugPanelSeat q z.2)
  have localBit (u : Addr) (v : Bool) :
      Win H true (f (u,.inr (.inl ⟨v,()⟩))) ↔ permitted (p u) v := by
    rw [← h,← subtree_exact]
    exact embed (H := H) (run_bound (B v) t) (fun z => (z.1,.inr (.inl ⟨v,z.2⟩)))
      (by rintro ⟨_,_⟩ ⟨_,_⟩; simp) (fun _ _ => Iff.rfl) (u,q v)
  have st (u : Addr) (v : Bool) (P) : H.step (f (u,.inl v)) P ↔
      G.step (u,.inl v) (fun k z => P k (f z)) := by
    simp [H,G,run,Cost.evalTest,panels,f,plugPanelSeat,evalState,exits]
  refine restrict_game (G := G) (run_bound _ _) f ?_ ?_ ([],.inl i)
  · rintro ⟨u,v|(_|(_|⟨_,_⟩))⟩ P k w
    · exact (st u v P).mp w
    · exact (localBit _ _).mp ((one_step (run_bound _ _) _).mpr (H.mono _ _ _ k w))
    · exact w
    · exact w
  · rintro ⟨u,v|(_|(_|⟨_,_⟩))⟩ P k w
    · exact (st u v P).mpr w
    · exact H.mono _ _ _ k ((one_step (run_bound _ _) _).mp ((localBit _ _).mpr w))
    · exact w
    · exact w

variable {G : Type} [Listable Q] [Listable G] [Inhabited G] [Fintype Q] [Fintype G]
    (M : MachineRule Q (Sheet G)) (a b c : G)

def panelSign (J : Band) (i : Bool) (t : Tree (Annotated J (Glyph Q (Sheet G)))) :=
  soundFlags M a b c t ∧ Layouts J (Readable J M) (Prod.fst ∘ t) ∧ ¬ Accept (panels J (Glyph Q (Sheet G))) (.inl (!i)) t

theorem panel_regular (J : Band) (i) : Regular (panelSign M a b c J i) := by
  have d : Regular (Readable J M) := by
    obtain ⟨S,f,B,e⟩ := legal_regular M
    refine ⟨J,iff_language (print_exact J J B) ?_⟩
    intro t
    simp only [e]
    rfl
  obtain ⟨K,Y,f,B,q,h⟩ := regular_layouts d
  have v : Regular (fun t : Tree (Annotated J (Glyph Q (Sheet G))) => Layouts J (Readable J M) (Prod.fst ∘ t)) :=
    ⟨K,Y,f,pull B Prod.fst,q,fun t => h (Prod.fst ∘ t)⟩
  exact regular_and ⟨_,sound_flags_test M a b c J⟩
    (regular_and v (regular_not ⟨_,PanelSeat,inferInstance,panels J (Glyph Q (Sheet G)),.inl (!i),fun _ => Iff.rfl⟩))

abbrev inputSign (J : Band) (n : ℕ) := loaded_SignedInk J M (loaded M (a :: b :: List.replicate n c)) (n+2)

theorem panel_truth (t : SheetTree J Q (Sheet G)) (n : ℕ) (i : Bool) :
    inputSign M a b c J n i t ↔
    Layouts J (Readable J M) t ∧
      ¬ Accept (panels J (Glyph Q (Sheet G))) (.inl (!i)) (fun u => (t u,claimAt M a b c n t u)) := by
  let s := loaded M (a :: b :: List.replicate n c)
  obtain ⟨x⟩ := fixed_available (show Recognizes (larger J) (loaded_startInk J s (n+2)) from by
    let al : Listing (Ink J (Glyph Q (Sheet G))) := ⟨Finset.univ.toList,by simp,inferInstance⟩
    obtain ⟨g,_,v⟩ := ink_seed_code J al M a b c
    rw [show loaded_startInk J s (n+2) = _ from (v n).symm]
    exact fixed_language (fixedCode al (.inl (pad J)) (larger J) (g n)))
  obtain ⟨y⟩ := fixed_available (errors_read J Q G)
  let z := ink_leaves x y
  have eq := Cost.possible_exact (fun i => (z i).test) (fun i => (z i).start)
    (unitTest J) (D := Readable J M) (loaded_ink_disjoint J M s (n+2)) (fun i => (z i).spec) unit_exact
  have k := panel_exact (fun i => (z i).test) (fun i => (z i).start) t
    (claimAt M a b c n t) (by
      intro u j
      rw [(z j).spec]
      unfold ink_allowed s
      rw [ink_rows]
      rfl) (!i)
  rw [← k]
  constructor
  · rintro ⟨u,l,rfl⟩
    refine ⟨⟨u,rfl⟩,fun a => ?_⟩
    have bad := l _ ((eq u _).mp a)
    cases i <;> contradiction
  · rintro ⟨⟨u,rfl⟩,l⟩
    refine ⟨u,fun j v => ?_,rfl⟩
    by_contra bad
    have t' : j = !i := by cases j <;> cases i <;> first | rfl | contradiction
    exact l ((eq u _).mpr (t' ▸ v))

theorem panel_sound (n : ℕ) (i : Bool) (t : Tree (Annotated J (Glyph Q (Sheet G))))
    (h : panelSign M a b c J i t) (r : checked treeEdges (Prod.snd ∘ t) (clockTest n)) :
    inputSign M a b c J n i (Prod.fst ∘ t) :=
  (panel_truth M a b c _ n i).mpr ⟨h.2.1,fun v => h.2.2
    (panel_mono _ (clock_sound M a b c n t h.1 r) _ v)⟩

def Witnesses {L : Bool → Band} {S : Bool → Type} (B : ∀ i, Test (L i) (Annotated J W) (S i)) (q : ∀ i, S i) (V : ℕ → Bool → Page J W → Prop) :=
  ∀ n i (t : Page J W), V n i t ↔
    ∃ w : Tree (Annotated J W), Accept (B i) (q i) w ∧
      checked treeEdges (Prod.snd ∘ w) (clockTest n) ∧ Prod.fst ∘ w = t

theorem witnesses_exist
    (J : Band) (M : MachineRule Q (Sheet G)) (a b c : G) :
    ∃ (L : Bool → Band) (S : Bool → Type) (_ : ∀ i, Fintype (S i))
      (B : ∀ i, Test (L i) (Annotated J (Glyph Q (Sheet G))) (S i)) (q : ∀ i, S i),
        Witnesses B q (inputSign M a b c J) := by
  have all := panel_regular M a b c J
  unfold Regular Recognizes at all
  choose L S f B q h using all
  refine ⟨L,S,f,B,q,fun n i t => ?_⟩
  constructor
  · intro z
    obtain ⟨k,g⟩ := claim_ok M a b c n t
    exact ⟨fun u => (t u,claimAt M a b c n t u),
      (h _ _).mpr ⟨k,(panel_truth M a b c t n i).mp z⟩,g,rfl⟩
  · rintro ⟨w,v,k,rfl⟩
    exact panel_sound M a b c _ _ _ ((h _ _).mp v) k

end OrderedGraph
end Index
