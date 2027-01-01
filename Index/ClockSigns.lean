module
public import Index.ClockRows
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open Effective

def permitted (p : Claims) (i : Bool) :=
  ((p (some (false,none)) ∨ p (some (true,none))) → i = true) ∧ (p none → i = false)

abbrev PanelSeat := EvalState (fun _ => Unit) (fun _ => Unit)

def panels (J : Band) : Test (room J) (Annotated J) PanelSeat where
  delta r a P := match r with
    | .inl v =>
      let b := EvenP (color J a.1.2)
      if a.1.1 then P (false,evalState _ ⟨(b,v),()⟩,base (room J))
      else if b then P (false,.inl (!v),base (room J))
      else P (false,.inr (.inl ⟨v,()⟩),base (room J))
    | .inr (.inl x) => permitted a.2 x.1
    | .inr (.inr (.inl y)) =>
      ∃ i, P (true,.inl i,base (room J)) ∧ (unitTest J y.1).delta y.2 (a.1,i)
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

theorem panel_mono (t : Board J) {p r : Tree Claims} (h : ∀ u j, p u j → r u j) (i : Bool) :
    Accept (panels J) (.inl i) (fun u => (t u,r u)) →
    Accept (panels J) (.inl i) (fun u => (t u,p u)) := by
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

theorem panel_exact (B : ∀ i, Test (room J) (Letter J) (Y i)) (q : ∀ i, Y i)
    (t : Board J) (p : Tree Claims)
    (h : ∀ u i, Accept (B i) (q i) (subtree t u) ↔ permitted (p u) i) (i : Bool) :
    Accept (evalTest B q (unitTest J) (fun _ => ())) (.inl i) t ↔
      Accept (panels J) (.inl i) (fun u => (t u,p u)) := by
  let H := run (evalTest B q (unitTest J) (fun _ => ())) t
  let G := run (panels J) (fun u => (t u,p u))
  let f := fun z : Pos PanelSeat => (z.1,plugPanelSeat q z.2)
  have localBit (u : Addr) (v : Bool) :
      Win H true (f (u,.inr (.inl ⟨v,()⟩))) ↔ permitted (p u) v := by
    rw [← h,← subtree_exact]
    exact embed (H := H) (run_bound (B v) t) (fun z => (z.1,.inr (.inl ⟨v,z.2⟩)))
      (by rintro ⟨_,_⟩ ⟨_,_⟩; simp) (fun _ _ => Iff.rfl) (u,q v)
  have st (u : Addr) (v : Bool) (P) : H.step (f (u,.inl v)) P ↔
      G.step (u,.inl v) (fun k z => P k (f z)) := by
    simp [H,G,run,evalTest,panels,f,plugPanelSeat,evalState,exits]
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

variable {G : Type} [Listable Q] [Listable G] [Inhabited G]
    (M : MachineRule Q (Sheet G)) (a b c : G)

def panelSign (J : Band) (i : Bool) (t : Tree (Annotated J)) :=
  soundFlags M a b c t ∧ Forms J (Compile.Domain J M) (Prod.fst ∘ t) ∧ ¬ Accept (panels J) (.inl (!i)) t

theorem panel_regular (J : Band) (i) : Regular (panelSign M a b c J i) := by
  obtain ⟨K,Y,f,B,q,h⟩ := regular_forms (J := J) ⟨_,fixed_language (domainCode J M)⟩
  have v : Regular (fun t : Tree (Annotated J) => Forms J (Compile.Domain J M) (Prod.fst ∘ t)) :=
    ⟨K,Y,f,pull B Prod.fst,q,fun t => h (Prod.fst ∘ t)⟩
  exact regular_and ⟨_,sound_flags_test M a b c J⟩
    (regular_and v (regular_not ⟨_,PanelSeat,inferInstance,panels J,.inl (!i),fun _ => Iff.rfl⟩))

abbrev inputSign (J : Band) (n : ℕ) := RawSign J M (loaded M (a :: b :: List.replicate n c)) (n+2)

theorem panel_truth (t : Board J) (n : ℕ) (i : Bool) :
    inputSign M a b c J n i t ↔
    Forms J (Compile.Domain J M) t ∧
      ¬ Accept (panels J) (.inl (!i)) (fun u => (t u,claimAt M a b c n t u)) := by
  let s := loaded M (a :: b :: List.replicate n c)
  obtain ⟨g,_,v⟩ := seed_code J M a b c
  have x : FixedTable (larger J) (SeedPos J s (n+2)) := (v n) ▸ boardCode J (g n)
  let y := errorCode J M
  let z := leaves x y
  rw [inputSign,RawSign,← signs_exact (domainCode J M) x y (seed_valid J M s (n+2)).2.1,
    (signTable _ _ _ _).spec]
  apply and_congr Iff.rfl
  apply not_congr
  apply panel_exact (fun i => (z i).test) (fun i => (z i).start)
  intro u j
  rw [(z j).spec]
  unfold Effective.allowed s
  rw [rows]
  rfl

theorem panel_sound (n : ℕ) (i : Bool) (t : Tree (Annotated J))
    (h : panelSign M a b c J i t) (r : checked treeEdges (Prod.snd ∘ t) (clockTest n)) :
    inputSign M a b c J n i (Prod.fst ∘ t) :=
  (panel_truth M a b c _ n i).mpr ⟨h.2.1,fun v => h.2.2
    (panel_mono _ (clock_sound M a b c n t h.1 r) _ v)⟩

end SerialProof
end Index
