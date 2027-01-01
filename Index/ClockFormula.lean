module
public import Index.ClockRows
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

variable {D : Type} [Fintype D] (o : List (Bit A D)) (p : D → Claims) (i : Bool)

noncomputable def inspectFlag (b : Bool) (r : Claims → Prop) : Probe J Z :=
  many true (fun y => nest true (route b (probePath (.inr (i,y)) o ++ [true])) (.atom Prod.snd))
    (Finset.univ.filter (fun y => r (p y))).toList

noncomputable def inspectCheck : Check → Bool → Probe J Z
  | .flag r, b => inspectFlag o p i b r
  | .both r s, b => .conj (inspectCheck r b) (inspectCheck s b)
  | .either r s, b => .disj (inspectCheck r b) (inspectCheck s b)
  | .step r, b => nest false (route b [false,false]) (inspectCheck r false)

theorem inspect_ready (r : Check) (b : Bool) : Green (J := J) (Z := Z) (inspectCheck o p i r b) := by
  induction r generalizing b with
  | flag =>
    exact many_ready _ _ _ (fun _ => nest_ready _ _ ⟨trivial,
      fun _ _ h w => le_antisymm le_top (w ▸ h.2)⟩)
  | both _ _ f g => exact green_and (f b) (g b)
  | either _ _ f g => exact green_or (f b) (g b)
  | step _ f => exact nest_ready _ _ (f false)

theorem inspect_exact (M : LampFrame Z X) (x : X)
    (ex : exclusiveBits (lit o M x)) (t : SidePoint M.edge x → D)
    (h : ∀ y, lit o M x y (.inr (i,t y))) (r : Check) (z : SidePoint M.edge x) :
    interp M (J := J) (inspectCheck o p i r (locate x z.val).2) Empty.elim (locate x z.val).1 ↔
      holds (reachableSide M.edge x) (p ∘ t) r z := by
  induction r generalizing z with
  | flag r =>
    rw [inspectCheck,inspectFlag,many_some]
    have eq (y : D) : interp M (J := J)
        (nest true (route (locate x z.val).2 (probePath (.inr (i,y)) o ++ [true])) (.atom Prod.snd))
        Empty.elim (locate x z.val).1 ↔ lit o M x z (.inr (i,y)) := by
      rw [nest_eval]
      unfold lit serialBits
      cases z.val <;> rfl
    simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,eq]
    exact ⟨fun ⟨y,v,w⟩ => show r (p (t z)) from (ex.2 i z y _ w (h z)) ▸ v,fun v => ⟨_,v,h z⟩⟩
  | both _ _ f g => exact and_congr (f z) (g z)
  | either _ _ f g => exact or_congr (f z) (g z)
  | step r f =>
    let P := fun y : X × Bool => interp M (J := J) (inspectCheck o p i r y.2) Empty.elim y.1
    rw [inspectCheck,nest_eval]
    refine (place_step x z false false P).symm.trans ?_
    exact forall_congr' (fun y => imp_congr_right (fun _ => f y))

def descendAll (b : Bool) {V : Type} (v : Mu J Bool A V) : Mu J Bool A V :=
  .conj (nest false (route b [false,false]) v) (nest false (route b [true,false]) v)

def invariantBody (v : Probe J Z) : Mu J Bool (Z × Bool) (Option Empty) :=
  .conj (liftVar some v) (descendAll false (.var none))

def insist (v : Bool → Probe J Z) : Probe J Z :=
  .conj (v true) (descendAll true (.bind (sink J true) (invariantBody (v false))))

theorem insist_ready {v : Bool → Probe J Z} (r : ∀ b, Green (v b)) : Green (insist v) := by
  have k := lift_ready (v false) some Empty.elim (extendEnv Empty.elim (sink J true))
    (r false) (fun y => y.elim)
  have m : Green (J := J) (.bind (sink J true) (invariantBody (v false))) :=
    ⟨⟨fun y => y.elim,k.1,trivial,trivial⟩,k.2,trivial,trivial⟩
  exact green_and (r true) (green_and (nest_ready _ _ m) (nest_ready _ _ m))

theorem insist_exact (M : LampFrame Z X) (x : X) (v : Bool → Probe J Z) :
    interp M (insist v) Empty.elim x ↔ ∀ z : SidePoint M.edge x,
      interp M (v (locate x z.val).2) Empty.elim (locate x z.val).1 := by
  let F := bindMap (interp M (invariantBody (v false))) Empty.elim
  let R := fun (b : Bool) (y : X) (P : Preds X) =>
    ∀ d, walk false M.edge (route b [d,false]) y P
  have step (b : Bool) (y : X) (P : Preds X) :
      interp M (J := J) (descendAll b (.var none)) (extendEnv Empty.elim P) y ↔ R b y P := by
    unfold R
    rw [Bool.forall_bool]
    exact and_congr (nest_eval _ _ _ _ _ _) (nest_eval _ _ _ _ _ _)
  have unfoldingF (P : Preds X) (y) : F P y ↔ interp M (v false) Empty.elim y ∧ R false y P := by
    refine and_congr ?_ (step _ _ _)
    rw [lift_interp]
    rfl
  have root : interp M (insist v) Empty.elim x ↔ interp M (v true) Empty.elim x ∧ R true x F.gfp := by
    have eq : interp M (.bind (sink J true) (invariantBody (v false))) Empty.elim = F.gfp := by
      change muFix (EvenP (color J (sink J true))) F = _
      rw [sink_color]
      rfl
    apply and_congr Iff.rfl
    unfold R
    rw [Bool.forall_bool]
    refine and_congr ?_ ?_ <;> rw [nest_eval,eq]
  rw [root]
  constructor
  · rintro ⟨a,s⟩ z
    have next (y : SidePoint M.edge x) (d : Bool) (P : Preds X)
        (w : R (locate x y.val).2 (locate x y.val).1 P) (t : SidePoint M.edge x)
        (h : reachableSide M.edge x d y t) : P (locate x t.val).1 :=
      (place_step x y d false (fun r => P r.1)).mpr (w d) t h
    suffices ∀ y : SidePoint M.edge x,
        interp M (v (locate x y.val).2) Empty.elim (locate x y.val).1 ∧
        R (locate x y.val).2 (locate x y.val).1 F.gfp from (this z).1
    intro y
    obtain ⟨u,w⟩ := reaches_side _ _ y
    induction u generalizing y with
    | nil =>
      change y = sideRoot _ _ at w
      subst y
      exact ⟨a,s⟩
    | cons d u ih =>
      obtain ⟨t,r,h⟩ := w
      have k := (unfoldingF _ _).mp (F.map_gfp.ge _ (next t d _ (ih t r).2 y h))
      obtain ⟨z',j,_⟩ := h
      rw [j] at k ⊢
      exact k
  · intro w
    let P := fun y => ∃ z : SidePoint M.edge x, z.val = some y
    have s (z : SidePoint M.edge x) : R (locate x z.val).2 (locate x z.val).1 P := by
      intro d
      apply (place_step x z d false (fun r => P r.1)).mp
      rintro y ⟨u,h,_⟩
      exact ⟨y,by rw [h]; rfl⟩
    have sub : P ≤ F.gfp := by
      apply F.le_gfp
      rintro y ⟨z,h⟩
      have a := w z
      have k := s z
      rw [h] at a k
      exact (unfoldingF _ _).mpr ⟨a,k⟩
    exact ⟨w (sideRoot _ _),fun d y h => sub _ (s (sideRoot _ _) d y h)⟩

end SerialProof
end Index
