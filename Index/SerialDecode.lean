module
public import Index.SerialForecast
public import Index.Visible
@[expose] public section
namespace Index
open scoped Classical
open Mark
variable {A D X Z : Type} {J : Band}

-- The carrier can be the reachable part of a side structure. No
-- determinism, branching bound or countability is imposed on it.
structure SideTests (Z A D : Type) where
  base : (Z → A) → Prop
  correct : Bool → (Z → D) → Prop
  letter : Bool → D → A

abbrev SignalsAt (Z A D : Type) := Z → Bit A D → Prop

def exclusiveBits (s : SignalsAt Z A D) :=
  (∀ z a b, s z (.inl a) → s z (.inl b) → a = b) ∧
    ∀ i z a b, s z (.inr (i,a)) → s z (.inr (i,b)) → a = b

def readBase (B : SideTests Z A D) (s : SignalsAt Z A D) :=
  ∃ x, (∀ z, s z (.inl (x z))) ∧ B.base x

def readPair (B : SideTests Z A D) (s : SignalsAt Z A D) :=
  ∀ i, ∃ c, (∀ z, s z (.inr (i,c z))) ∧ B.correct i c

def differentAt (B : SideTests Z A D) (s : SignalsAt Z A D) (i : Bool) :=
  ∃ z a b, s z (.inl a) ∧ s z (.inr (i,b)) ∧ a ≠ B.letter i b

noncomputable def graphDecode (B : SideTests Z A D) (s : SignalsAt Z A D) :=
  if ¬ exclusiveBits s then Value.top else
    if readBase B s then
      if readPair B s then
        if differentAt B s true then
          if differentAt B s false then .top else .letter (.force false)
        else .letter (.force true)
      else .letter .free
    else if readPair B s then .letter .stop else .bottom

theorem graph_decode_tree (U : Tree A → Prop) {V : Bool → Tree A → Prop}
    (C : Certificates A D V) (s : Side A D) :
    graphDecode ⟨U,C.correct,C.letter⟩ (tracks s) = decode U C s := by
  have e : ¬ exclusiveBits (tracks s) ↔ Clash s := by
    unfold exclusiveBits Clash Collision
    rw [not_and_or]
    push Not
    rfl
  unfold graphDecode decode
  simp only [e]
  rfl

def ValueIncreases (v w : Value) :=
  (v ≠ .bottom → w ≠ .bottom) ∧ (v = .top → w = .top) ∧
    ∀ i j, v = .letter i → w = .letter j → Raises i j

theorem graph_decode_order (B : SideTests Z A D) {s t : SignalsAt Z A D}
    (m : ∀ z a, s z a → t z a) : ValueIncreases (graphDecode B s) (graphDecode B t) := by
  have cl : ¬ exclusiveBits s → ¬ exclusiveBits t :=
    fun n h => n ⟨fun _ _ _ r l => h.1 _ _ _ (m _ _ r) (m _ _ l),
      fun _ _ _ _ r l => h.2 _ _ _ _ (m _ _ r) (m _ _ l)⟩
  have base : readBase B s → readBase B t :=
    fun ⟨x,r,g⟩ => ⟨x,fun z => m _ _ (r z),g⟩
  have cert : readPair B s → readPair B t := by
    intro h i
    obtain ⟨x,r,g⟩ := h i
    exact ⟨x,fun z => m _ _ (r z),g⟩
  have eq : exclusiveBits t → readBase B s → readPair B s → s = t := by
    rintro n ⟨x,r,_⟩ c
    funext z a
    apply propext
    refine ⟨m z a,?_⟩
    rcases a with a|⟨i,b⟩
    · intro v
      rw [n.1 _ _ _ v (m _ _ (r z))]
      exact r z
    · obtain ⟨y,h,_⟩ := c i
      intro v
      rw [n.2 _ _ _ _ v (m _ _ (h z))]
      exact h z
  by_cases n : exclusiveBits t
  · have l : exclusiveBits s := Classical.byContradiction (fun u => cl u n)
    by_cases b : readBase B s
    · by_cases c : readPair B s
      · rw [eq n b c]
        exact ⟨id,id,fun _ _ r p => Or.inl (Value.letter.inj (r.symm.trans p))⟩
      simp only [ValueIncreases,graphDecode,n,l,b,c,base b,not_true_eq_false,ite_false,ite_true]
      split_ifs <;> simp [Raises,Lower]
    · by_cases c : readPair B s
      · simp only [ValueIncreases,graphDecode,n,l,b,c,cert c,not_true_eq_false,ite_false,ite_true]
        split_ifs <;> simp [Raises,Lower]
      · simp [ValueIncreases,graphDecode,l,b,c]
  · simp [ValueIncreases,graphDecode,n]

def SerialTotal (e : Edges X) (x : X) (g : X → Letter J) (v : X → Value) :=
  (∀ t, Resolution e x t → ∀ u, (g (t u)).1 = false → v (t u) ≠ .bottom) ∧
    ((∃ t, Resolution e x t ∧ ∃ u, (g (t u)).1 = false ∧ v (t u) = .top) ∨
      SerialWin e x g (ordinary ∘ v))

theorem total_order {e : Edges X} (m : FullEdges e) {x : X} {g : X → Letter J}
    {v w : X → Value} (a : ∀ y, ValueIncreases (v y) (w y)) :
    SerialTotal e x g v → SerialTotal e x g w := by
  rintro ⟨ok,p⟩
  have good := fun t r u h => (a _).1 (ok t r u h)
  refine ⟨good,or_iff_not_imp_left.mpr ?_⟩
  intro no
  have step : ∀ t, Resolution e x t → ∀ u, (g (t u)).1 = false →
      Raises (ordinary (v (t u))) (ordinary (w (t u))) := by
    intro t r u h
    have eq : ∀ z : Value, z ≠ .bottom → z ≠ .top → z = .letter (ordinary z) := by
      rintro (_|_|_) <;> simp [ordinary]
    have nt : w (t u) ≠ .top := fun d => no ⟨t,r,u,h,d⟩
    exact (a _).2.2 _ _ (eq _ (ok t r u h) (mt (a _).2.1 nt)) (eq _ (good t r u h) nt)
  have win := p.resolve_left (fun ⟨t,r,u,h,l⟩ => no ⟨t,r,u,h,(a _).2.1 l⟩)
  rw [serial_win_exact m] at win ⊢
  obtain ⟨all,t,r,wins⟩ := win
  refine ⟨?_,t,r,(raises_game (g := g ∘ t) (f := (ordinary ∘ v) ∘ t)
    (h := (ordinary ∘ w) ∘ t) (step t r) ⟨all _ r,wins⟩).2⟩
  intro s b path d often
  apply all s b path d
  intro n
  obtain ⟨i,l,z,h⟩ := often n
  refine ⟨i,l,z,?_⟩
  rcases step s b _ z with k|⟨_,j,k⟩
  · exact k.trans h
  · exact (show force j ≠ free by simp) (k.symm.trans h) |>.elim

theorem total_functional {e : Edges X} (m : FullEdges e) (x : X)
    (g : X → Letter (up J)) (v : X → Value) {t : Tree X}
    (r : Resolution e x t) (one : ∀ s, Resolution e x s → s = t) :
    SerialTotal e x g v ↔ exposedGame (g ∘ t) (v ∘ t) := by
  simp only [SerialTotal,serial_win_exact m,exposedGame,F,Function.comp_apply]
  simp only [show ∀ s, Resolution e x s ↔ s = t from fun s =>
    ⟨one s,fun l => l.symm ▸ r⟩,forall_eq,exists_eq_left]
  rfl

end Index
