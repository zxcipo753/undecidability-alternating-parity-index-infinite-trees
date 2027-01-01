module
public import Index.WordCompiler
@[expose] public section
namespace Index
namespace Compile
variable {Q G A : Type}

-- The continuation specifications keep the two halves of a zipped
-- configuration synchronized. Each construction produces executable data.
def plan_rep (a : A) : Plan (fun P => ∃ n, P (List.replicate n a)) := by
  apply plan_eq (plan_many (fun _ : Unit => a))
  intro P
  constructor
  · rintro ⟨x,e⟩
    exact ⟨x.length,by simpa using e⟩
  · rintro ⟨n,e⟩
    exact ⟨List.replicate n (),by simpa using e⟩

def plan_plus (a : A) : Plan (fun P => ∃ n, 0 < n ∧ P (List.replicate n a)) := by
  apply plan_eq (plan_cat (plan_one a) (plan_rep a))
  intro P
  exact ⟨fun ⟨n,e⟩ => ⟨n+1,by omega,by simpa only [List.replicate_succ,List.singleton_append] using e⟩,
    fun ⟨n,h,e⟩ => ⟨n-1,by simpa only [List.singleton_append,← List.replicate_succ,Nat.sub_add_cancel h] using e⟩⟩

def plan_duo (a b : A) : Plan (fun P => ∃ i j, 0 < i+j ∧
    P (List.replicate i a ++ List.replicate j b)) := by
  apply plan_eq (plan_or (plan_cat (plan_plus a) (plan_rep b))
    (plan_cat (plan_rep a) (plan_plus b)))
  intro P
  constructor
  · rintro (⟨i,h,j,e⟩|⟨i,j,h,e⟩) <;> exact ⟨i,j,by omega,e⟩
  · rintro ⟨i,j,h,e⟩
    by_cases d : 0 < i
    · exact Or.inl ⟨i,d,j,e⟩
    · exact Or.inr ⟨i,j,by omega,e⟩

def plan_sides [Listable G] (g : G) (f : G → A) (k : ℕ) (mid : List A) (free : Bool) :
    Plan (fun P => ∃ n m t, (free = true ∨ n = 0) ∧
      P (segment f t 0 n ++ mid ++ segment f t (n+k) m)) := by
  have left : Plan (fun P => ∃ x : List G, (free = true ∨ x.length = 0) ∧ P (x.map f)) := by
    cases free
    · exact plan_eq (plan_nil A) (by intro P; simp)
    · exact plan_eq (plan_many f) (by intro P; simp)
  apply plan_eq (plan_cat (plan_cat left (plan_fixed mid)) (plan_many f))
  intro P
  constructor
  · rintro ⟨x,a,y,h⟩
    let t := fun i => if i < x.length then x.getD i g else y.getD (i-(x.length+k)) g
    have r := segment_spec g f x 0 t (by intro i l; simp [t,l])
    have s := segment_spec g f y (x.length+k) t (by
      intro i _
      simp [t,show ¬ x.length+k+i < x.length by omega])
    exact ⟨x.length,y.length,t,a,by rwa [r,s]⟩
  · rintro ⟨n,m,t,a,h⟩
    exact ⟨(List.range n).map (fun i => t (0+i)),by simpa using a,
      (List.range m).map (fun i => t (n+k+i)),by simpa [List.map_map,Function.comp_def,segment] using h⟩

def plan_cells [Listable Q] [Listable G] :
    Plan (fun P => ∃ (c : Config Q G), ∃ l, c.head < l ∧ P (cellWord c l)) := by
  have u := fun q : Q => plan_union (fun a : G =>
    plan_sides a (plainCell Q) 1 [headCell q a] true)
  apply plan_eq (plan_union u)
  intro P
  constructor
  · rintro ⟨q,a,n,m,t,_,h⟩
    let c : Config Q G := ⟨q,n,fun i => if i = n then a else t i⟩
    refine ⟨c,n+1+m,show n < n+1+m by omega,?_⟩
    rw [cell_word_split _ _ (show n < n+1+m by omega)]
    have left : segment (plainCell Q) c.tape 0 n = segment (plainCell Q) t 0 n := by
      apply List.map_congr_left
      intro i l
      simp [c,(List.mem_range.mp l).ne]
    have right : segment (plainCell Q) c.tape (n+1) m = segment (plainCell Q) t (n+1) m := by
      apply List.map_congr_left
      intro i _
      simp [c,show n+1+i ≠ n by omega]
    change P (segment (plainCell Q) c.tape 0 n ++ [headCell q (c.tape n)] ++
      segment (plainCell Q) c.tape (n+1) (n+1+m-(n+1)))
    rw [left,Nat.add_sub_cancel_left,right,show c.tape n = a by simp [c]]
    exact h
  · rintro ⟨c,l,p,h⟩
    rw [cell_word_split c l p] at h
    exact ⟨c.control,c.tape c.head,c.head,l-(c.head+1),c.tape,Or.inl rfl,h⟩

def plan_flag (v : Bool) :
    Plan (fun P : Text Q G → Prop => ∃ i a p, 0 < i+a ∧ p ≤ i ∧ (p < i ↔ v = true) ∧
      P (flagged i a p)) := by
  cases v
  · apply plan_eq (plan_duo mark (digit false))
    intro P
    constructor
    · rintro ⟨i,a,b,h⟩
      exact ⟨i,a,i,b,le_rfl,by simp,by simpa [flagged] using h⟩
    · rintro ⟨i,a,p,b,e,m,h⟩
      have : p = i := by simp at m; omega
      subst p
      exact ⟨i,a,b,by simpa [flagged] using h⟩
  · apply plan_eq (plan_cat (plan_cat (plan_rep mark) (plan_plus (digit true)))
      (plan_rep (digit false)))
    intro P
    constructor
    · rintro ⟨p,n,z,a,h⟩
      exact ⟨p+n,a,p,by omega,by omega,by simp [z],by simpa [flagged] using h⟩
    · rintro ⟨i,a,p,_,_,m,h⟩
      exact ⟨p,i-p,Nat.sub_pos_of_lt (m.mpr rfl),a,h⟩

def plan_initial (M : MachineRule Q G) :
    Plan (fun P => ∃ l, 0 < l ∧ P (firstField (initialConfig M) l false)) := by
  let x : Text Q G := [modeGlyph false,headCell M.initial M.zero]
  let y := plainCell Q M.zero
  have eq : ∀ n, firstField (initialConfig M) (n+1) false =
      x ++ List.replicate n y ++ [separatorGlyph] := by
    intro n
    simp [firstField,initialConfig,List.range_succ_eq_map,List.map_map,Function.comp_def,
      x,y,modeGlyph,headCell,plainCell]
  apply plan_eq (plan_cat (plan_cat (plan_fixed x) (plan_rep y)) (plan_one separatorGlyph))
  intro P
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n+1,by omega,by rw [eq]; exact h⟩
  · rintro ⟨_|n,u,h⟩
    · omega
    · rw [eq] at h; exact ⟨n,h⟩

def plan_start (M : MachineRule Q G) :
    Plan (fun P => ∃ x, Starts M x ∧ P x) := by
  apply plan_eq (plan_cat (plan_cat (plan_cat (plan_initial M) (plan_plus (digit false)))
    (plan_one separatorGlyph)) (plan_plus (digit false)))
  intro P
  constructor
  · rintro ⟨l,h,a,u,b,v,e⟩
    exact ⟨_,⟨l,a,b,⟨h,by omega,by omega⟩,rfl⟩,by simpa [plain_parts,unary] using e⟩
  · rintro ⟨_,⟨l,a,b,⟨h,u,v⟩,rfl⟩,e⟩
    change 0 < l at h
    exact ⟨l,h,a,by omega,b,by omega,by simpa [plain_parts,unary] using e⟩

def plan_first [Listable Q] [Listable G] (b : Bool) :
    Plan (fun P => ∃ (c : Config Q G), ∃ l, c.head < l ∧ P (firstField c l b)) := by
  apply plan_eq (plan_cat (plan_cat (plan_one (modeGlyph (Q := Q) (G := G) b))
    plan_cells) (plan_one separatorGlyph))
  intro P
  exact ⟨fun ⟨c,l,h,e⟩ => ⟨c,l,h,e⟩,fun ⟨c,l,h,e⟩ => ⟨c,l,h,e⟩⟩

def plan_plain (Q G : Type) [Listable Q] [Listable G] :
    Plan (fun P : Text Q G → Prop => ∃ c l i a j b, Room c l i a j b ∧
      P (plain c l i a j b)) := by
  have u := plan_duo (A := Glyph Q G) (digit true) (digit false)
  apply plan_eq (plan_cat (plan_cat (plan_cat (plan_first false) u)
    (plan_one separatorGlyph)) u)
  intro P
  constructor
  · rintro ⟨c,l,h,i,a,m,j,b,n,e⟩
    exact ⟨c,l,i,a,j,b,⟨h,m,n⟩,by rw [plain_parts]; exact e⟩
  · rintro ⟨c,l,i,a,j,b,⟨h,m,n⟩,e⟩
    rw [plain_parts] at e
    exact ⟨c,l,h,i,a,m,j,b,n,e⟩

def plan_check [Listable Q] [Listable G] (u v : Bool) :
    Plan (fun P : Text Q G → Prop => ∃ c l i a j b p q, Room c l i a j b ∧
      p ≤ i ∧ q ≤ j ∧ (p < i ↔ u = true) ∧ (q < j ↔ v = true) ∧ P (testing c l i a j b p q)) := by
  apply plan_eq (plan_cat (plan_cat (plan_cat (plan_first true) (plan_flag u))
    (plan_one separatorGlyph)) (plan_flag v))
  intro P
  constructor
  · rintro ⟨c,l,h,i,a,p,m,e,s,j,b,q,n,d,r,w⟩
    exact ⟨c,l,i,a,j,b,p,q,⟨h,m,n⟩,e,d,s,r,by rw [test_parts]; exact w⟩
  · rintro ⟨c,l,i,a,j,b,p,q,⟨h,m,n⟩,e,d,s,r,w⟩
    rw [test_parts] at w
    exact ⟨c,l,h,i,a,p,m,e,s,j,b,q,n,d,r,w⟩

def plan_vertex (Q G : Type) [Listable Q] [Listable G] :
    Plan (fun P : Text Q G → Prop => ∃ x, Vertex x ∧ P x) := by
  apply plan_eq (plan_or (plan_plain Q G) (plan_union (fun u => plan_union
    (fun v => plan_check (Q := Q) (G := G) u v))))
  intro P
  constructor
  · rintro (⟨c,l,i,a,j,b,h,e⟩|⟨u,v,c,l,i,a,j,b,p,q,h,m,n,_,_,e⟩)
    · exact ⟨_,.ordinary c l i a j b h,e⟩
    · exact ⟨_,.check c l i a j b p q h m n,e⟩
  · rintro ⟨x,h,e⟩
    cases h with
    | ordinary c l i a j b h => exact Or.inl ⟨c,l,i,a,j,b,h,e⟩
    | check c l i a j b p q h m n =>
      exact Or.inr ⟨decide (p < i),decide (q < j),c,l,i,a,j,b,p,q,h,m,n,
        decide_eq_true_iff.symm,decide_eq_true_iff.symm,e⟩

def plan_errors (Q G : Type) [Listable Q] [Listable G] :
    Plan (fun P : Text Q G → Prop => ∃ x, Errors x ∧ P x) := by
  apply plan_eq (plan_union (fun u => plan_check (Q := Q) (G := G) u (!u)))
  intro P
  constructor
  · rintro ⟨u,c,l,i,a,j,b,p,q,h,m,n,s,t,e⟩
    refine ⟨_,⟨c,l,i,a,j,b,p,q,h,?_,rfl⟩,e⟩
    cases u <;> simp at s t <;> omega
  · rintro ⟨_,⟨c,l,i,a,j,b,p,q,h,w,rfl⟩,e⟩
    rcases w with ⟨rfl,t⟩|⟨t,rfl⟩
    · exact ⟨false,c,l,_,a,_,b,_,_,h,le_rfl,t.le,by simp,by simp [t],e⟩
    · exact ⟨true,c,l,_,a,_,b,_,_,h,t.le,le_rfl,by simp [t],by simp,e⟩

def tagged_plan {L : List A → Prop} (b : Plan (fun P => ∃ x, L x ∧ P x)) :
    Plan (fun P => ∃ z, Tagged L z ∧ P z) := by
  apply plan_eq (plan_union (fun i : Bool => plan_map b (fun a => (Sum.inl (i,a) : Sym A))))
  intro P
  simp only [Tagged,tagWord]
  exact ⟨fun ⟨i,x,a,h⟩ => ⟨_,⟨i,x,a,rfl⟩,h⟩,fun ⟨_,⟨i,x,a,rfl⟩,h⟩ => ⟨i,x,a,h⟩⟩

def plan_stay [Listable G] (q r : Q) (a b : G) (free : Bool) :
    Plan (fun P => ∃ h l t, h < l ∧ (free = true ∨ h = 0) ∧ P (pairWord q r a b h h l t)) := by
  apply plan_eq (plan_sides a (copyCell Q) 1 [(headCell q a,headCell r b)] free)
  intro P
  constructor
  · rintro ⟨n,m,t,p,h⟩
    refine ⟨n,n+1+m,t,by omega,p,?_⟩
    rw [stationary _ _ _ _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    exact h
  · rintro ⟨n,l,t,p,e,h⟩
    rw [stationary _ _ _ _ _ _ _ p] at h
    exact ⟨n,_,t,e,h⟩

def plan_move [Listable G] (q r : Q) (a b : G) (d : Bool) :
    Plan (fun P => ∃ n l t, n+2 ≤ l ∧
      P (pairWord q r a b (nearHead d n) (nearHead (!d) n) l t)) := by
  apply plan_eq (plan_union (fun x => plan_sides a (copyCell Q) 2 (movingPair q r a b x d) true))
  intro P
  constructor
  · rintro ⟨x,n,m,t,_,e⟩
    let k := nearHead (!d) n
    have z : k = n ∨ k = n+1 := by simp only [k,nearHead]; split <;> simp
    let s := fun i => if i = k then x else t i
    have l : segment (copyCell Q) s 0 n = segment (copyCell Q) t 0 n := by
      apply List.map_congr_left
      intro i b
      have := List.mem_range.mp b
      simp [s,show i ≠ k by omega]
    have h : segment (copyCell Q) s (n+2) m = segment (copyCell Q) t (n+2) m := by
      apply List.map_congr_left
      intro i _
      simp [s,show n+2+i ≠ k by omega]
    refine ⟨n,n+2+m,s,by omega,?_⟩
    rw [moving _ _ _ _ _ _ _ _ (by omega),Nat.add_sub_cancel_left,l,h,
      show s (nearHead (!d) n) = x by simp [s,k]]
    exact e
  · rintro ⟨n,l,t,p,h⟩
    rw [moving _ _ _ _ _ _ _ _ p] at h
    exact ⟨_,n,_,t,Or.inl rfl,h⟩

def plan_displacement [Listable G] (q r : Q) (a b : G) (d : Option Bool) :
    Plan (fun P => ∃ h l t, h < l ∧ moveHead h d < l ∧
      P (pairWord q r a b h (moveHead h d) l t)) := by
  rcases d with _|(_|_)
  · apply plan_eq (plan_stay q r a b true)
    intro P
    simp [moveHead]
  · apply plan_eq (plan_or (plan_stay q r a b false) (plan_move q r a b false))
    intro P
    constructor
    · rintro (⟨h,l,t,u,e,z⟩|⟨n,l,t,u,z⟩)
      · obtain rfl : h = 0 := by simpa using e
        exact ⟨0,l,t,u,u,z⟩
      · exact ⟨n+1,l,t,u,show n < l by omega,z⟩
    · rintro ⟨_|n,l,t,h,_,e⟩
      · exact Or.inl ⟨0,l,t,h,Or.inr rfl,e⟩
      · exact Or.inr ⟨n,l,t,h,e⟩
  · apply plan_eq (plan_move q r a b true)
    intro P
    exact ⟨fun ⟨n,l,t,h,e⟩ => ⟨n,l,t,by omega,h,e⟩,fun ⟨n,l,t,_,h,e⟩ => ⟨n,l,t,h,e⟩⟩

def plan_run_cells [Listable Q] [Listable G] (M : MachineRule Q G) :
    Plan (fun P => ∃ c d l, stepConfig M c = some d ∧ c.head < l ∧ d.head < l ∧
      P ((cellWord c l).zip (cellWord d l))) := by
  letI := (listing Q).eq
  letI := (listing G).eq
  apply plan_eq (plan_union (fun q => plan_union (fun a =>
    plan_union (fun z : Q × G × Option Bool => plan_when (M.rule q a = some z)
      (plan_displacement q z.1 a z.2.1 z.2.2)))))
  intro P
  constructor
  · rintro ⟨q,a,⟨r,b,w⟩,rule,h,l,t,u,v,e⟩
    let c : Config Q G := ⟨q,h,fun i => if i = h then a else t i⟩
    let d : Config Q G := ⟨r,moveHead h w,fun i => if i = h then b else t i⟩
    refine ⟨c,d,l,?_,u,v,?_⟩
    · simp [stepConfig,c,rule,d]
      funext i
      split <;> simp_all
    · rw [zip_cells]
      exact e
  · rintro ⟨c,d,l,step,u,v,e⟩
    unfold stepConfig at step
    obtain ⟨z,rule,rfl⟩ := Option.map_eq_some_iff.mp step
    refine ⟨c.control,c.tape c.head,z,rule,c.head,l,c.tape,u,v,?_⟩
    rw [zip_cells] at e
    unfold pairWord
    convert e using 2
    funext i
    by_cases h : i = c.head <;> simp [pairCell,cellAt,h]

def plan_increment (Q G : Type) :
    Plan (fun P : List (Twin Q G) → Prop => ∃ i a,
      P ((unary i (a+1)).zip (unary (i+1) a))) := by
  apply plan_eq (plan_cat (plan_cat (plan_rep (digit true,digit true))
    (plan_one (digit false,digit true))) (plan_rep (digit false,digit false)))
  intro P
  have e : ∀ i a, (unary (Q := Q) (G := G) i (a+1)).zip (unary (Q := Q) (G := G) (i+1) a) =
      List.replicate i (digit true,digit true) ++ [(digit false,digit true)] ++
      List.replicate a (digit false,digit false) := by
    intro i a
    unfold unary
    rw [List.replicate_succ' (n := i),List.append_assoc,List.replicate_succ (n := a),
      List.zip_append (by simp)]
    simp [List.zip_replicate]
  simp only [e]

def plan_tick_field (Q G : Type) :
    Plan (fun P : List (Twin Q G) → Prop => ∃ i a p, p < i ∧
      P ((flagged i a p).zip (flagged i a (p+1)))) := by
  apply plan_eq (plan_cat (plan_cat (plan_cat (plan_rep (mark,mark))
    (plan_one (digit true,mark))) (plan_rep (digit true,digit true)))
    (plan_rep (digit false,digit false)))
  intro P
  have e : ∀ i a p, p < i →
      (flagged (Q := Q) (G := G) i a p).zip (flagged (Q := Q) (G := G) i a (p+1)) =
      List.replicate p (mark,mark) ++ [(digit true,mark)] ++
        List.replicate (i-(p+1)) (digit true,digit true) ++ List.replicate a (digit false,digit false) := by
    intro i a p h
    unfold flagged
    rw [List.zip_append (by simp; omega),List.replicate_succ' (n := p),List.append_assoc,
      show i-p = (i-(p+1))+1 by omega,List.replicate_succ (n := i-(p+1)),
      List.zip_append (by simp)]
    simp [List.zip_replicate]
  constructor
  · rintro ⟨p,n,a,h⟩
    refine ⟨p+1+n,a,p,by omega,?_⟩
    rw [e _ _ _ (by omega),Nat.add_sub_cancel_left]
    exact h
  · rintro ⟨i,a,p,l,h⟩
    rw [e i a p l] at h
    exact ⟨p,_,a,h⟩

def plan_same_first [Listable Q] [Listable G] (i j : Bool) :
    Plan (fun P : List (Twin Q G) → Prop => ∃ c l, c.head < l ∧
      P ((firstField c l i).zip (firstField c l j))) := by
  apply plan_eq (plan_cat (plan_cat (plan_one (modeGlyph i,modeGlyph j))
    (plan_map (plan_cells (Q := Q) (G := G)) (fun x => (x,x))))
    (plan_one (separatorGlyph,separatorGlyph)))
  intro P
  simp only [first_pair,duplicate_word]

def plan_paired_run [Listable Q] [Listable G] (M : MachineRule Q G) :
    Plan (fun P => ∃ c d l i a j b, stepConfig M c = some d ∧ c.head < l ∧ d.head < l ∧
      P ((plain c l i (a+1) j (b+1)).zip (plain d l (i+1) a (j+1) b))) := by
  have first : Plan (fun P => ∃ c d l, stepConfig M c = some d ∧ c.head < l ∧ d.head < l ∧
      P ((firstField c l false).zip (firstField d l false))) := by
    apply plan_eq (plan_cat (plan_cat (plan_one (modeGlyph false,modeGlyph false))
      (plan_run_cells M)) (plan_one (separatorGlyph,separatorGlyph)))
    intro P
    simp only [first_pair]
  have u := plan_increment Q G
  apply plan_eq (plan_cat (plan_cat (plan_cat first u) (plan_one (separatorGlyph,separatorGlyph))) u)
  intro P
  have e : ∀ (c d : Config Q G) l i a j b,
      (plain c l i (a+1) j (b+1)).zip (plain d l (i+1) a (j+1) b) =
      (firstField c l false).zip (firstField d l false) ++
      (unary i (a+1)).zip (unary (i+1) a) ++ [(separatorGlyph,separatorGlyph)] ++
      (unary j (b+1)).zip (unary (j+1) b) := by
    intro c d l i a j b
    rw [plain_parts,plain_parts,pair_fields (by simp [firstField]) (by simp [unary]; omega)]
  simp only [e]
  exact ⟨fun ⟨c,d,l,s,h,k,i,a,j,b,z⟩ => ⟨c,d,l,i,a,j,b,s,h,k,z⟩,
    fun ⟨c,d,l,i,a,j,b,s,h,k,z⟩ => ⟨c,d,l,s,h,k,i,a,j,b,z⟩⟩

def plan_paired_enter (Q G : Type) [Listable Q] [Listable G] :
    Plan (fun P : List (Twin Q G) → Prop => ∃ c l i a j b, Room c l i a j b ∧
      P ((plain c l i a j b).zip (testing c l i a j b 0 0))) := by
  have u : Plan (fun P : List (Twin Q G) → Prop => ∃ i a, 0 < i+a ∧
      P ((unary i a).zip (flagged i a 0))) := by
    apply plan_eq (plan_map (plan_duo (A := Glyph Q G) (digit true) (digit false)) (fun z => (z,z)))
    intro P
    simp [unary,flagged,duplicate_word]
  apply plan_eq (plan_cat (plan_cat (plan_cat (plan_same_first false true) u)
    (plan_one (separatorGlyph,separatorGlyph))) u)
  intro P
  constructor
  · rintro ⟨c,l,h,i,a,r,j,b,s,e⟩
    refine ⟨c,l,i,a,j,b,⟨h,r,s⟩,?_⟩
    rw [plain_parts,test_parts,pair_fields (by simp [firstField]) (by simp [unary,flagged])]
    exact e
  · rintro ⟨c,l,i,a,j,b,⟨h,r,s⟩,e⟩
    rw [plain_parts,test_parts,pair_fields (by simp [firstField]) (by simp [unary,flagged])] at e
    exact ⟨c,l,h,i,a,r,j,b,s,e⟩

def plan_paired_tick (Q G : Type) [Listable Q] [Listable G] :
    Plan (fun P : List (Twin Q G) → Prop => ∃ c l i a j b p q,
      Room c l i a j b ∧ p < i ∧ q < j ∧
      P ((testing c l i a j b p q).zip (testing c l i a j b (p+1) (q+1)))) := by
  have u := plan_tick_field Q G
  apply plan_eq (plan_cat (plan_cat (plan_cat (plan_same_first true true) u)
    (plan_one (separatorGlyph,separatorGlyph))) u)
  intro P
  constructor
  · rintro ⟨c,l,h,i,a,p,r,j,b,q,s,e⟩
    refine ⟨c,l,i,a,j,b,p,q,⟨h,by omega,by omega⟩,r,s,?_⟩
    rw [test_parts,test_parts,pair_fields rfl (by simp [flagged]; omega)]
    exact e
  · rintro ⟨c,l,i,a,j,b,p,q,⟨h,_,_⟩,r,s,e⟩
    rw [test_parts,test_parts,pair_fields rfl (by simp [flagged]; omega)] at e
    exact ⟨c,l,h,i,a,p,r,j,b,q,s,e⟩

def plan_forward [Listable Q] [Listable G] (M : MachineRule Q G) :
    Plan (fun P => ∃ x y, Forward M x y ∧ P (x.zip y)) := by
  apply plan_eq (plan_or (plan_paired_run M)
    (plan_or (plan_paired_enter Q G) (plan_paired_tick Q G)))
  intro P
  constructor
  · rintro (⟨c,d,l,i,a,j,b,e,u,v,h⟩|⟨c,l,i,a,j,b,m,h⟩|⟨c,l,i,a,j,b,p,q,m,u,v,h⟩)
    · exact ⟨_,_,.run c d l i a j b e u v,h⟩
    · exact ⟨_,_,.enter c l i a j b m,h⟩
    · exact ⟨_,_,.tick c l i a j b p q m u v,h⟩
  · rintro ⟨x,y,e,h⟩
    cases e with
    | run c d l i a j b e u v => exact Or.inl ⟨c,d,l,i,a,j,b,e,u,v,h⟩
    | enter c l i a j b m => exact Or.inr (Or.inl ⟨c,l,i,a,j,b,m,h⟩)
    | tick c l i a j b p q m u v => exact Or.inr (Or.inr ⟨c,l,i,a,j,b,p,q,m,u,v,h⟩)

def plan_links [Listable Q] [Listable G] (M : MachineRule Q G) :
    Plan (fun P => ∃ x y, Vertex x ∧ Vertex y ∧ (x = y ∨ Edge M x y) ∧ P (x.zip y)) := by
  have f := plan_forward M
  apply plan_eq (plan_or (plan_map (plan_vertex Q G) (fun a => (a,a)))
    (plan_or f (plan_map f Prod.swap)))
  intro P
  constructor
  · rintro (⟨x,v,h⟩|⟨x,y,e,h⟩|⟨x,y,e,h⟩)
    · exact ⟨x,x,v,v,Or.inl rfl,by rwa [duplicate_word]⟩
    · have d := forward_vertices M e
      exact ⟨x,y,d.1,d.2,Or.inr (Or.inl e),h⟩
    · have d := forward_vertices M e
      exact ⟨y,x,d.2,d.1,Or.inr (Or.inr e),by simpa only [swap_zip] using h⟩
  · rintro ⟨x,y,v,_,rfl|(e|e),h⟩
    · rw [duplicate_word] at h; exact Or.inl ⟨x,v,h⟩
    · exact Or.inr (Or.inl ⟨x,y,e,h⟩)
    · exact Or.inr (Or.inr ⟨y,x,e,by simpa only [swap_zip] using h⟩)

def legal_plan [Listable Q] [Listable G] (M : MachineRule Q G) : Plan (fun P => ∃ z, Legal Vertex (Edge M) z ∧ P z) := by
  have low := plan_union (fun i : Bool => plan_map (plan_vertex Q G)
    (fun a => (Sum.inl (i,a) : Sym (Glyph Q G))))
  have high := plan_map (plan_links M) (fun z => (Sum.inr z : Sym (Glyph Q G)))
  apply plan_eq (plan_or low high)
  intro P
  constructor
  · rintro (⟨i,x,v,h⟩|⟨x,y,v,w,e,h⟩)
    · exact ⟨_,.inl ⟨i,x,v,rfl⟩,h⟩
    · exact ⟨_,.inr ⟨x,y,v,w,e,rfl⟩,h⟩
  · rintro ⟨_,(⟨i,x,v,rfl⟩|⟨x,y,v,w,e,rfl⟩),h⟩
    · exact .inl ⟨i,x,v,h⟩
    · exact .inr ⟨x,y,v,w,e,h⟩

variable [Listable A] {L : List A → Prop}

def readerFor (r : Plan (fun P => ∃ x, L x ∧ P x)) : DFA A :=
  letI := (listing A).eq
  r.run A id

theorem reader_for (r : Plan (fun P => ∃ x, L x ∧ P x)) (w : List A) :
    Hits (readerFor r) w ↔ L w := by
  let _ := (listing A).eq
  simpa [readerFor] using (r.correct A id (fun x => x = w)).symm

end Compile
end Index
