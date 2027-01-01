module
public import Index.MachineCover
public import Index.PositiveGap
@[expose] public section
namespace Index
namespace Compile
variable {J K : Band} {A D : Type} {U : Tree A → Prop} {V : Bool → Tree A → Prop}
  {C : Certificates A D V}

-- The wide recognizer runs the modified parity game directly. Keep
-- the guard in the short band and embed it only after compilation.
structure Span (J K : Band) where
  low : Color J → Color K
  high : Color (up J) → Color K
  correct : ∀ {X Y : Type} (B : Test J X Y) q t,
    Accept (widen B low) q t ↔ Accept B q t
  exactColor : ∀ i, color K (high i) = color (up J) i

def firstSpan (J : Band) : Span J (larger J) :=
  ⟨keep J,bump J,fun B _ _ => by unfold Accept; rw [widen_run B (keep J) (fun _ => rfl)],
    by intro i; simp [color,bump,larger,up]; omega⟩

def secondSpan (J : Band) : Span J (larger (up J)) :=
  ⟨plusTwo J,keep (up J),two_equiv,fun _ => rfl⟩

def embedTable (s : Span J K) {L : Tree A → Prop} (x : FixedTable J L) : FixedTable K L :=
  recolor x s.low (s.correct x.test x.start)

def requestList : Listing Request :=
  ⟨[.cert,.hard false,.hard true,.predict false,.predict true],
    by rintro (_|(_|_)|(_|_)) <;> decide,inferInstance⟩

def wideCode (al : Listing A) (dl : Listing D) (x : FixedTable J U)
    (ok : ∀ i, FixedTable J (C.correct i)) :
    (r : Request) → FixedTable J (fun t : Board J => answersWide U C (listedSide (bitList al dl) t) r)
  | .cert => certCode al dl ok
  | .hard i => shieldAnd (baseCode al dl x)
      (shieldAnd (certCode al dl ok) (mismatchCode al dl J C (!i)))
  | .predict _ => baseCode al dl x

def avoidBottom {R : Board J → Prop} (x : FixedTable K R) :
    FixedTable K (fun t : Board J =>
      ∀ u, (skeleton t u).1 = false → R (subtree t (true::slot u))) := by
  let p := fun z : Signals (Letter J) Unit => z.1.1 = false → z.2 ()
  let B := everywhere K p
  have m : MonotoneInput B := fun _ _ _ _ _ v h => ⟨fun e => v _ (h.1 e),h.2⟩
  let b : SignalTable B := ⟨fun _ a h w => decide ((a.1 = false → h () = true) ∧
    ∀ i, w (i,(),sink K true) = true),fun _ _ _ _ => decide_eq_true_iff⟩
  exact fixedChange (fixedExpand (K := fun _ : Unit => R)
    listUnit listUnit m b () (fun _ => x)) (fun _ => all_exact _ _ _)

def findTop {R : Board J → Prop} (x : FixedTable K R) :
    FixedTable K (fun t : Board J =>
      ∃ u, (skeleton t u).1 = false ∧ R (subtree t (true::slot u))) := by
  let p := fun z : Signals (Letter J) Unit => z.1.1 = false ∧ z.2 ()
  let B := somewhere K p
  have m : MonotoneInput B := fun _ _ _ _ _ v => Or.imp (fun h => ⟨h.1,v _ h.2⟩) id
  let b : SignalTable B := ⟨fun _ a h w => decide ((a.1 = false ∧ h () = true) ∨
    ∃ i, w (i,(),sink K false) = true),fun _ _ _ _ => decide_eq_true_iff⟩
  exact fixedChange (fixedExpand (K := fun _ : Unit => R)
    listUnit listUnit m b () (fun _ => x)) (fun _ => some_exact _ _ _)

def guard (a : Pair J true) : Test J (Signals (Letter J) Request) (Phase J) :=
  pull (guardTest a) (fun z => (z.1,adjusted z.2))

theorem guard_mono (a : Pair J true) : MonotoneInput (guard a) :=
  fun q s x y P => path_mono a q (s,false) x y P

def guardRow (a : Pair J true) : SignalTable (guard a) := by
  refine ⟨fun q s v w => match q with
    | none => decide ((∀ i, w (i,none,a.low) = true) ∧ ∀ k, EvenP (level J k) = false →
        ∀ i, w (i,some (k,false),a.low) = true)
    | some (k,p) => decide (level J s.2 ≤ level J k →
        (∀ i, w (i,some (k,p),a.low) = true) ∧
        ((if p then level J s.2 = level J k else s.1 = false ∧ ¬ v .cert = true) →
          ∀ i, w (i,some (k,!p),a.high) = true)),?_⟩
  rintro (_|⟨k,p⟩) s v w <;> rw [decide_eq_true_eq]
  · constructor
    · intro h i c t e
      cases e with
      | wait => exact h.1 i
      | start k o => exact h.2 k o i
    · exact fun h => ⟨fun i => h _ _ _ .wait,fun k o i => h _ _ _ (.start k o)⟩
  · constructor
    · intro h i c t e
      cases e with
      | skip _ _ l => exact (h l).1 i
      | take _ _ l b => exact (h l).2 b i
    · exact fun h l => ⟨fun i => h _ _ _ (.skip k p l),fun e i => h _ _ _ (.take k p l e)⟩

def play (s : Span J K) : Test K (Signals (Letter J) Request) Unit where
  delta _ z P := allow z.1.1 z.2 (fun i => P (i,(),s.high z.1.2))
  mono _ _ _ _ h := allow_mono (fun _ => id) (fun _ => h _)

def playRow (s : Span J K) : SignalTable (play s) := by
  refine ⟨fun _ a v w => if a.1 then decide (∃ i, w (i,(),s.high a.2) = true)
    else decide ((v (.predict false) = true ∧ ∀ i, w (i,(),s.high a.2) = true) ∨
      ∃ i, v (.hard i) = true ∧ w (i,(),s.high a.2) = true),?_⟩
  intro q a v w
  cases e : a.1 <;> simp only [play,allow,e,ite_true,Bool.false_eq_true,ite_false,decide_eq_true_eq]

def totalCode (width : 3 ≤ J.width) (s : Span J K) (al : Listing A) (dl : Listing D)
    (x : FixedTable J U) (ok : ∀ i, FixedTable J (C.correct i))
    (dis : ∀ t, V false t → ¬ V true t) :
    FixedTable K (total (J := J) (listedDecode al dl U C)) := by
  let a := evenPair J width
  let d := wideCode al dl x ok
  let L := fun r (t : Board J) => answersWide U C (listedSide (bitList al dl) t) r
  let b := avoidBottom (bottomCode al dl x ok)
  let t := findTop (topCode al dl x ok)
  let path := fixedExpand requestList (listing (Phase J)) (guard_mono a) (guardRow a) none d
  have mono : MonotoneInput (play s) := fun _ _ _ _ _ m => allow_mono m (fun _ => id)
  let game := fixedExpand requestList listUnit mono (playRow s) () (fun i => embedTable s (d i))
  refine fixedChange (fixedAnd (embedTable s b) (fixedOr (embedTable s t)
    (fixedAnd (embedTable s path) game))) ?_
  intro y
  let sides := fun u => listedSide (bitList al dl) (subtree y (true::slot u))
  let v := decode U C ∘ sides
  let f := ordinary ∘ v
  let g := skeleton y
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  change (N ∧ (P ∨ Accept (guard a) none (sample L y) ∧ Accept (play s) () (sample L y))) ↔
    (N ∧ (P ∨ F g f))
  refine and_congr_right (fun h => ?_)
  by_cases z : P
  · exact iff_of_true (.inl z) (.inl z)
  simp only [z,false_or]
  have ans : ∀ u, (g u).1 = false → decode U C (sides u) = .letter (f u) := by
    intro u e
    change v u = .letter (ordinary (v u))
    cases k : v u with
    | bottom => exact False.elim (h u e k)
    | top => exact False.elim (z ⟨u,e,k⟩)
    | letter => rfl
  have good : Valid g f (fun u => adjusted (sample L y u).2) :=
    fun u h => (wide_table dis (ans u h)).1
  refine and_congr (path_test (even_adjacent width) good) ?_
  apply embed (mod_bound g f) (fun u => (u,())) (fun _ _ h => congrArg Prod.fst h) _ []
  intro u Y
  change legal (g u).1 (f u) (fun i => Y (priority g u) (i::u,())) ↔
    allow (g u).1 (answersWide U C (sides u)) (fun i => Y (color K (s.high (g u).2)) (i::u,()))
  rw [s.exactColor]
  cases h : (g u).1
  · exact ((wide_table dis (ans u h)).2 _).symm
  · rfl

end Compile
end Index
