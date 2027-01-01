module
public import Index.Deadline
@[expose] public section
namespace Index
open scoped Classical
variable {Q G : Type}

def capNat (H n : ℕ) : Fin (H+1) := ⟨min n H,by omega⟩

theorem cap_step (H n : ℕ) :
    capNat H ((capNat H n).val+1) = capNat H (n+1) := by
  apply Fin.ext
  simp only [capNat]
  omega

theorem cap_inj {H i j : ℕ} (lt : i < H) (e : capNat H i = capNat H j) : i = j := by
  have := congrArg Fin.val e
  simp only [capNat] at this
  omega

abbrev Window (Q G : Type) (N : ℕ) :=
  Fin (N+1) × (Fin N → Option (G × Option Q))

def cellAt (c : Config Q G) (i : ℕ) :=
  (c.tape i,if i = c.head then some c.control else none)

def window (N : ℕ) (c : Config Q G) (l : ℕ) : Window Q G N :=
  (capNat N l, fun i => if i.val < l then some (cellAt c i.val) else none)

def pushCell {N : ℕ} (w : Window Q G N) (a : Glyph Q G) : Window Q G N :=
  match a with
  | .inl z => (capNat N (w.1.val+1), fun i => if i.val = w.1.val then some z else w.2 i)
  | .inr _ => w

theorem window_succ (N : ℕ) (c : Config Q G) (l : ℕ) :
    pushCell (window N c l) (.inl (cellAt c l)) = window N c (l+1) := by
  refine Prod.ext (cap_step N l) ?_
  funext i
  change (if i.val = min l N then some (cellAt c l)
    else if i.val < l then some (cellAt c i.val) else none) =
    (if i.val < l+1 then some (cellAt c i.val) else none)
  by_cases h : i.val = min l N
  · have e : i.val = l := by omega
    rw [ite_eq_left h,e,ite_eq_left (by omega : l < l+1)]
  · simp only [ite_eq_right h,show (i.val < l+1) = (i.val < l) from propext (by omega)]

theorem window_splice {N l k : ℕ} {c d : Config Q G}
    (h : window N c l = window N d k) (a : c.head < l) (b : c.head < N) (u : ℕ → G) :
    splice c (min l N) u = splice d (min k N) u := by
  have w := congrArg (fun s => s.1.val) h
  change min l N = min k N at w
  have all : ∀ i < min l N, cellAt c i = cellAt d i := by
    intro i t
    have e := congrFun (congrArg Prod.snd h) ⟨i,by omega⟩
    simpa only [window,ite_eq_left (show i < l by omega),ite_eq_left (show i < k by omega),
      Option.some.injEq] using e
  have eq := congrArg Prod.snd (all _ (lt_min a b))
  simp only [cellAt,ite_true] at eq
  split at eq
  next j =>
    refine Config.mk.injEq _ _ _ _ _ _ |>.mpr ⟨Option.some.inj eq,j,?_⟩
    funext i
    rw [← w]
    split
    next e => exact congrArg Prod.fst (all _ e)
    next => rfl
  next => contradiction

abbrev Meter (H : ℕ) := Bool × Fin (H+1) × Fin (H+1) × Fin (H+1) × Fin (H+1)
def meter (H : ℕ) (b : Bool) (i j p q : ℕ) : Meter H :=
  (b,capNat H i,capNat H j,capNat H p,capNat H q)

-- The phase flips at each separator. Marks count as ones as well.
def countGlyph {H : ℕ} (s : Meter H) (x : Glyph Q G) : Meter H :=
  let (b,i,j,p,q) := s
  match x with
  | .inr (.inr none) => (!b,i,j,p,q)
  | .inr (.inr (some none)) =>
    if b then (b,i,capNat H (j.val+1),p,capNat H (q.val+1))
    else (b,capNat H (i.val+1),j,capNat H (p.val+1),q)
  | .inr (.inr (some (some true))) =>
    if b then (b,i,capNat H (j.val+1),p,q)
    else (b,capNat H (i.val+1),j,p,q)
  | _ => s

abbrev Summary (Q G : Type) (H : ℕ) := Window Q G (H+H) × Meter H

def observe {H : ℕ} (s : Summary Q G H) (x : Glyph Q G) : Summary Q G H :=
  (pushCell s.1 x,countGlyph s.2 x)

def emptySummary (H : ℕ) : Summary Q G H :=
  ((capNat _ 0,fun _ => none),meter H true 0 0 0 0)

theorem first_summary (H : ℕ) (c : Config Q G) (l : ℕ) (b : Bool) :
    (firstField c l b).foldl observe (emptySummary H) =
      (window (H+H) c l,meter H false 0 0 0 0) := by
  have aux : ((List.range l).map (fun i => (Sum.inl (cellAt c i) : Glyph Q G))).foldl
      observe (emptySummary H) = (window (H+H) c l,meter H true 0 0 0 0) := by
    induction l with
    | zero => simp [emptySummary,window]
    | succ l ih =>
      rw [List.range_succ,List.map_append,List.foldl_append,ih]
      simp only [List.map_cons,List.map_nil,List.foldl_cons,List.foldl_nil,observe,window_succ]
      rfl
  unfold firstField
  rw [List.foldl_append,List.foldl_append]
  change observe (((List.range l).map (fun i => (Sum.inl (cellAt c i) : Glyph Q G))).foldl
    observe (emptySummary H)) separatorGlyph = _
  rw [aux]
  rfl

theorem zeros_summary {H : ℕ} (s : Summary Q G H) (n : ℕ) :
    (List.replicate n (digit false)).foldl observe s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact ih

theorem marks_summary {H : ℕ} (w : Window Q G (H+H)) (b : Bool) (i j p q n : ℕ) :
    (List.replicate n mark).foldl observe (w,meter H b i j p q) =
      (w,if b then meter H b i (j+n) p (q+n) else meter H b (i+n) j (p+n) q) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    cases b <;> simp only [List.foldl_cons,List.foldl_nil,observe,countGlyph,pushCell,meter,
      mark,ite_true,Bool.false_eq_true,ite_false,cap_step,Nat.add_succ]

theorem ones_summary {H : ℕ} (w : Window Q G (H+H)) (b : Bool) (i j p q n : ℕ) :
    (List.replicate n (digit true)).foldl observe (w,meter H b i j p q) =
      (w,if b then meter H b i (j+n) p q else meter H b (i+n) j p q) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ',List.foldl_append,ih]
    cases b <;> simp only [List.foldl_cons,List.foldl_nil,observe,countGlyph,pushCell,meter,
      digit,ite_true,Bool.false_eq_true,ite_false,cap_step,Nat.add_succ]

theorem switch_summary {H : ℕ} (w : Window Q G (H+H)) (i j p q : ℕ) :
    observe (w,meter H false i j p q) separatorGlyph = (w,meter H true i j p q) := rfl

theorem plain_summary (H : ℕ) (c : Config Q G) (l i a j b : ℕ) :
    (plain c l i a j b).foldl observe (emptySummary H) =
      (window (H+H) c l,meter H true i j 0 0) := by
  simp only [plain,field,restField,List.foldl_append,List.foldl_cons,List.foldl_nil,
    first_summary,zeros_summary,ones_summary,Bool.false_eq_true,ite_false,ite_true,
    switch_summary,Nat.zero_add]

theorem testing_summary (H : ℕ) (c : Config Q G) (l i a j b p q : ℕ)
    (u : p ≤ i) (v : q ≤ j) :
    (testing c l i a j b p q).foldl observe (emptySummary H) =
      (window (H+H) c l,meter H true i j p q) := by
  simp only [testing,List.foldl_append,List.foldl_cons,List.foldl_nil,first_summary,
    zeros_summary,ones_summary,marks_summary,Bool.false_eq_true,ite_false,ite_true,
    switch_summary,Nat.zero_add,Nat.add_sub_of_le u,Nat.add_sub_of_le v]

end Index
