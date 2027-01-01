module
public import Index.InkFlags
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 800000
variable {J K G : Band} {X Y Q A : Type}

open Mark
variable {D I : Type}

theorem ordered_room {R : A → A → Prop} {L : Tree A → Prop}
    (lt : J.width < G.width) (h : OrderedLanguage R J L) :
    OrderedLanguage R G L := by
  obtain ⟨S,f,B,q,p,e⟩ := h
  let l := List.finRange J.width
  have ord : l.Pairwise (· < ·) := List.pairwise_lt_finRange _
  have s : Supports B l := fun _ _ _ _ k => B.mono _ _ _ _ (fun x => k x (by simp [l]))
  obtain ⟨g,m⟩ : ∃ g : Color J → Color G, Renames l g := by
    rcases start_parity J l G.lo with v|v
    · exact fit_rename l ord _ v le_rfl (by simp [l]; omega)
    · exact fit_rename l ord _ v (by omega) (by simp [l]; omega)
  exact ⟨_,f,widen B g,q,fun r a b u _ => p r a b u _,
    fun t => (rename_index (K := G) s m t q).trans (e t)⟩

theorem ordered_lower_two {R : A → A → Prop} {L : Tree A → Prop}
    (h : OrderedLanguage R (up (up G)) L) : OrderedLanguage R G L := by
  obtain ⟨S,f,B,q,p,e⟩ := h
  let l := List.finRange (up (up G)).width
  have s : Supports B l := fun _ _ _ _ k => B.mono _ _ _ _ (fun x => k x (by simp [l]))
  let g := fun i : Color (up (up G)) => (i : Color G)
  have eq : ∀ i, color (up (up G)) i = color G (g i)+1+1 := by
    intro i; simp only [color,up,g]; omega
  have m : Renames (K := G) l g := ⟨by intro i _; rw [eq,parity_succ,parity_succ,Bool.not_not],
    by intro i _ j _; rw [eq,eq]; omega⟩
  exact ⟨_,f,widen B g,q,fun r a b u _ => p r a b u _,
    fun t => (rename_index (K := G) s m t q).trans (e t)⟩

def socket (loc : I → Addr) (K : Band) (i : I) (t : View K) := (t (loc i)).2 = true
def panel (loc : I → Addr) (t : View K) : Bits I := Prod.snd ∘ sample (socket loc K) t

theorem display_order [Fintype I] (loc : I → Addr) (K : Band)
    {L : Bits I → Prop} (h : OrderedLanguage subset J L) :
    OrderedLanguage bitStep J (fun t : View K => L (panel loc t)) := by
  obtain ⟨S,f,B,q,m,e⟩ := h
  let T := pull B (Prod.snd : Signals (Letter K × Bool) I → _)
  have pos : MonotoneInput T := fun r _ _ _ P k => m r _ _ k P
  have ok : ∀ i, OrderedLanguage bitStep J (socket loc K i) :=
    fun i => ordered_address bitStep J (fun z => z.2 = true) (fun _ _ b _ => b.2.2) _
  exact ordered_iff (ordered_queries T q pos (fun _ _ _ _ _ _ => id) ok)
    (fun t => e (panel loc t))

def reading (loc : Port K X D → Addr) {V : Bool → Page K X → Prop}
    (C : Certificates (Ink K X) D V) (U : Page K X → Prop) (t : View K) :=
  report C U (panel loc t)

noncomputable def playOn (r : View K → Report) (x : View K) :=
  exposedGame (skeleton (Prod.fst ∘ x))
    (fun u => reply (r (subtree x (true::slot u))))

structure Inputs (R : (Letter K × Bool) → (Letter K × Bool) → Prop) (J : Band)
    (r : View K → Report) : Prop where
  first : ∀ a b, R a b → a.1 = b.1
  sound : ∀ t, GoodReport (r t)
  dom : OrderedLanguage R J (fun t => (r t).baseOK)
  check : OrderedLanguage R J (fun t => (r t).checks)
  diff : ∀ i, OrderedLanguage R J (fun t => (r t).miss i)

variable {R : (Letter K × Bool) → (Letter K × Bool) → Prop} {r : View K → Report}

theorem protect_game (h : Inputs R J r) {L : View K → Prop} (ok : OrderedLanguage R J L)
    (works : ∀ x : View K, ∀ f : Tree Mark,
      (∀ u, (x (slot u)).1.1 = false → reply (r (subtree x (true::slot u))) = .letter (f u)) →
      (L x ↔ F (skeleton (Prod.fst ∘ x)) f)) : OrderedLanguage R J (playOn r) := by
  let d := fun x => reply (r x)
  let bn := fun _ : Unit => fun t => d t ≠ .bottom
  let bt := fun _ : Unit => fun t => d t = .top
  let nn := fun x : Signals (Letter K × Bool) Unit => x.1.1.1 = false → x.2 ()
  let tt := fun x : Signals (Letter K × Bool) Unit => x.1.1.1 = false ∧ x.2 ()
  have bot : OrderedLanguage R J (bn ()) :=
    ordered_iff (ordered_or h.dom h.check) (fun t => (extremes (r t)).1.symm)
  have top : OrderedLanguage R J (bt ()) :=
    ordered_iff (ordered_and h.dom (ordered_and h.check
      (ordered_and (h.diff false) (h.diff true)))) (fun t => (extremes (r t)).2.symm)
  have n := ordered_iff (ordered_queries (K := bn) (everywhere J nn) ()
    (fun _ _ _ _ _ m p => ⟨fun y => m _ (p.1 y),p.2⟩)
    (fun _ _ _ l _ _ p => ⟨fun y => p.1 (by rw [h.first _ _ l]; exact y),p.2⟩)
    (fun _ => bot)) (fun x => all_exact J nn (sample bn x))
  have t := ordered_iff (ordered_queries (K := bt) (somewhere J tt) ()
    (fun _ _ _ _ _ m => Or.imp (fun p => ⟨p.1,m _ p.2⟩) id)
    (fun _ _ _ l _ _ => Or.imp (fun p => ⟨by rw [← h.first _ _ l]; exact p.1,p.2⟩) id)
    (fun _ => top)) (fun x => some_exact J tt (sample bt x))
  apply ordered_iff (ordered_and n (ordered_or t ok))
  intro x
  let v := fun u => d (subtree x (true::slot u))
  let g := skeleton (Prod.fst ∘ x)
  let N := ∀ u, (g u).1 = false → v u ≠ .bottom
  let P := ∃ u, (g u).1 = false ∧ v u = .top
  change (N ∧ (P ∨ L x)) ↔ (N ∧ (P ∨ F g (fun u => ordinary (v u))))
  refine and_congr_right (fun y => ?_)
  by_cases z : P
  · exact iff_of_true (.inl z) (.inl z)
  simp only [z,false_or]
  apply works
  intro u a
  change v u = .letter (ordinary (v u))
  cases k : v u with
  | bottom => exact False.elim (y u a k)
  | top => exact False.elim (z ⟨u,a,k⟩)
  | letter => rfl

theorem forecast_game (h : Inputs R J r) (width : 3 ≤ J.width) (high : 3 ≤ K.width)
    (P : View K → Bool → Prop) (p : ∀ i, OrderedLanguage R J (fun t => P t i))
    (a : ∀ t, Accurate (r t) (P t)) : OrderedLanguage R J (playOn r) := by
  let ans := fun i t => forecastsFor (r t) (P t) i
  have tests : ∀ i, OrderedLanguage R J (ans i) := by
    rintro (_|i|i)
    · exact h.check
    · exact ordered_and h.dom (ordered_and h.check (h.diff (!i)))
    · exact ordered_and h.dom (p i)
  obtain ⟨M,⟨S,f,B,q,m,e⟩,z⟩ := forecasts_low high width
  let T := pull B (fun s : Signals (Letter K × Bool) Request => (s.1.1,flags s.2))
  have mono : MonotoneInput T := fun j x y z W k =>
    m j (x.1,flags y) (x.1,flags z) ⟨rfl,k _,fun _ => k _,fun _ => k _⟩ W
  have l := ordered_queries T q mono (fun j x y k p W => m j (x.1,flags p) (y.1,flags p)
    ⟨h.first _ _ k,id,fun _ => id,fun _ => id⟩ W) tests
  apply protect_game h l
  intro x u v
  exact (e _).trans (z _ u (fun i => flags (sample ans x i).2)
    (fun i b => accurate_table (h.sound _) (a _) _ (v i b)))

def highPlay (K : Band) : Test (up K) (SignalView K) Unit where
  delta _ z P := allow z.1.1.1 z.2 (fun i => P (i,(),z.1.1.2))
  mono _ _ _ _ h := allow_mono (fun _ => id) (fun _ => h _)

theorem upper_game (h : Inputs bitStep (up K) r) (high : 3 ≤ K.width) :
    OrderedLanguage bitStep (up K) (playOn r) := by
  let ans := fun i t => rawFlags (r t) i
  have tests : ∀ i, OrderedLanguage bitStep (up K) (ans i) := by
    rintro (_|i|i)
    · exact h.check
    · exact ordered_and h.dom (ordered_and h.check (h.diff (!i)))
    · exact h.dom
  obtain ⟨a,adj⟩ := adjacent_pair high true
  have s : Supports (pathOnly a) [a.low,a.high] := fun j x => guard_support a j (x.1.1,adjusted x.2)
  have lt : a.low < a.high := Nat.lt_of_add_lt_add_left a.lt
  have o : [a.low,a.high].Pairwise (· < ·) := by simp [lt]
  obtain ⟨d,b⟩ : ∃ d : Color K → Color (up K), Renames [a.low,a.high] d := by
    rcases start_parity K [a.low,a.high] (up K).lo with v|v
    · exact fit_rename _ o _ v le_rfl (by simp [up]; omega)
    · exact fit_rename _ o _ v (by omega) (by simp [up]; omega)
  let T := widen (pathOnly a) d
  have mono : MonotoneInput T := fun j x p z P =>
    path_mono a j x p z (fun w => P (w.1,w.2.1,d w.2.2))
  have path := ordered_queries T none mono (fun _ _ _ k _ _ =>
    by simp only [T,widen,pathOnly,pull,k.1]; exact id) tests
  have game := ordered_queries (highPlay K) ()
    (fun _ _ _ _ _ k => allow_mono k (fun _ => id))
    (fun _ _ _ k _ _ => by simp only [highPlay,k.1]; exact id) tests
  apply protect_game h (ordered_and path game)
  intro x u v
  let g := skeleton (Prod.fst ∘ x)
  have good : Valid g u (fun i => adjusted (sample ans x i).2) :=
    fun i b => (direct_table (h.sound _) (v i b)).1
  refine and_congr ((rename_index s b (sample ans x) none).trans (path_test adj good)) ?_
  apply embed (mod_bound g u) (fun i => (i,())) (fun _ _ k => congrArg Prod.fst k) _ []
  intro i Y
  change legal (g i).1 (u i) (fun j => Y (priority g i) (j::i,())) ↔
    allow (g i).1 (sample ans x i).2 (fun j => Y (priority g i) (j::i,()))
  cases b : (g i).1
  · exact ((direct_table (h.sound _) (v i b)).2 _).symm
  · rfl

end Cost
end Index
