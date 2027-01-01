module
public import Index.SkeletonNumbers
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {V I : Type}

def walk (b : Bool) (e : Edges X) (u : Addr) (x : X) (P : X → Prop) :=
  if b then ∃ y, endpoints e u x y ∧ P y else ∀ y, endpoints e u x y → P y

def nest (b : Bool) : Addr → Mu J Bool A V → Mu J Bool A V
  | [],p => p
  | d::u,p => nest b u (if b then .dia d p else .box d p)

theorem nest_ready {r : V → Color J} {R : A → A → Prop} (b : Bool) (u : Addr)
    {p : Mu J Bool A V} (m : Ready r R p) : Ready r R (nest b u p) := by
  induction u generalizing p with
  | nil => exact m
  | cons d u ih => rw [nest]; apply ih; split <;> exact m

theorem nest_eval (M : Frame Bool A X) (v : Valuation V X) (b : Bool) (u : Addr)
    (x : X) (p : Mu J Bool A V) :
    interp M (nest b u p) v x ↔ walk b M.edge u x (interp M p v) := by
  induction u generalizing p with
  | nil => cases b <;> simp [nest,walk,endpoints]
  | cons d u ih =>
    rw [nest,ih]
    cases b
    · exact ⟨fun h z ⟨y,s,t⟩ => h y s z t,fun h y s z t => h z ⟨y,s,t⟩⟩
    · exact ⟨fun ⟨y,s,z,t,h⟩ => ⟨z,⟨y,s,t⟩,h⟩,fun ⟨z,⟨y,s,t⟩,h⟩ => ⟨y,s,z,t,h⟩⟩

def route (b : Bool) (u : Addr) : Addr := if b then u ++ [true] else u

def lamp (p : I → Addr) (M : Frame Bool (A × Bool) X) (x : X) (b : Bool) (i : I) :=
  walk true M.edge (route b (p i)) x (fun y => (M.label y).2 = true)

def bitScheme (A : Type) (p : I → Addr) (B : Test J (I → Prop) Q) (m : Mode J Q) :
    Scheme J Bool (A × Bool) (Bool × Q) where
  step M x q P := B.delta q.2 (lamp p M x q.1) fun z =>
    walk (m z) M.edge (route q.1 [z.1,false]) x (P (z.2.2,false,z.2.1))
  mono _ _ _ _ _ h := B.mono _ _ _ _ fun z => by
    unfold walk
    split
    · exact fun ⟨y,a,t⟩ => ⟨y,a,h _ _ t⟩
    · exact fun f y a => h _ y (f y a)

def grows (u v : I → Prop) := ∀ i, u i → v i

theorem bit_printable [Fintype I] [Fintype Q] (A : Type) (p : I → Addr)
    (B : Test J (I → Prop) Q) (m : Mode J Q) (pos : OrderedTest grows B) :
    Printable (bitScheme A p B m) (varyBit (· ≤ ·)) := by
  intro V r H n
  let F : Bool → I ⊕ Atom J Q → Mu J Bool (A × Bool) V := fun b z =>
    match z with
    | .inl i => nest true (route b (p i)) (.atom Prod.snd)
    | .inr a => nest (m a) (route b [a.1,false]) (H (a.2.2,false,a.2.1))
  let G := fun q (s : I ⊕ Atom J Q → Prop) => B.delta q (s ∘ Sum.inl) (s ∘ Sum.inr)
  have g (q) : ∀ s t, (∀ i, s i → t i) → G q s → G q t :=
    fun _ _ h v => pos q _ _ (fun _ => h _) _ (B.mono _ _ _ _ (fun _ => h _) v)
  refine ⟨fun q => positiveDNF (F q.1) (G q.2),fun q => dnf_ready _ _ ?_,?_⟩
  · rintro (i|a)
    · exact nest_ready _ _ ⟨trivial,fun _ _ h w => le_antisymm le_top (w ▸ h.2)⟩
    · exact nest_ready _ _ (n _)
  · intro X M v x q
    rw [dnf_exact M v x _ _ (g _)]
    simp only [G,Function.comp_def,F,nest_eval]
    rfl

def locate (x : X) : Option X → X × Bool
  | none => (x,true)
  | some y => (y,false)

def place (x : X) (z : SidePoint e x × Q) : X × Bool × Q :=
  ((locate x z.1.val).1,(locate x z.1.val).2,z.2)

theorem place_inj (e : Edges X) (x : X) : Function.Injective (place (Q := Q) (e := e) x) := by
  rintro ⟨⟨_|y,_⟩,a⟩ ⟨⟨_|z,_⟩,b⟩ <;> simp [place,locate]

theorem place_step (x : X) (z : SidePoint e x) (d b : Bool) (P : X × Bool → Prop) :
    realize b (reachableSide e x) d z (fun y => P (locate x y.val)) ↔
      walk b e (route (locate x z.val).2 [d,false]) (locate x z.val).1 (fun y => P (y,false)) := by
  let r := sideRoute x z.val [d,false]
  have h : r = ((locate x z.val).1,route (locate x z.val).2 [d,false]) := by
    unfold r
    cases z.val <;> rfl
  have next (y : X) (u : endpoints e r.2 r.1 y) :
      ∃ w : SidePoint e x, reachableSide e x d z w ∧ w.val = some y := by
    obtain ⟨s,t⟩ := z.property
    have a : sideEdges e x d z.val (some y) := ⟨y,rfl,u⟩
    exact ⟨⟨some y,d::s,z.val,t,a⟩,a,rfl⟩
  suffices realize b (reachableSide e x) d z (fun y => P (locate x y.val)) ↔
      walk b e r.2 r.1 (fun y => P (y,false)) by rw [h] at this; exact this
  cases b
  · constructor
    · intro v y a
      obtain ⟨w,t,l⟩ := next y a
      simpa only [l,locate] using v w t
    · rintro v w ⟨y,l,a⟩
      rw [l]
      exact v y a
  · constructor
    · rintro ⟨w,⟨y,l,a⟩,v⟩
      rw [l] at v
      exact ⟨y,a,v⟩
    · rintro ⟨y,a,v⟩
      obtain ⟨w,t,l⟩ := next y a
      exact ⟨w,t,by dsimp only; rw [l]; exact v⟩

variable {D : Type}

abbrev LampFrame (A X : Type) := Frame Bool (A × Bool) X
abbrev Probe (J : Band) (A : Type) := Mu J Bool (A × Bool) Empty
abbrev lit (o : List (Bit A D)) (M : LampFrame Z X) (x : X) :=
  serialBits o M.edge x (Prod.snd ∘ M.label)

theorem side_formula [Fintype A] [Fintype D] [Fintype Q] (Z : Type)
    (o : List (Bit A D)) (B : Test J (Bit A D → Prop) Q) (q : Q)
    (m : Mode J Q) (pos : OrderedTest grows B) :
    ∃ t : Probe J Z, Ready Empty.elim (varyBit (· ≤ ·)) t ∧
      ∀ (X : Type) (M : LampFrame Z X) (x : X), interp M t Empty.elim x ↔
        Win (mixed (reachableSide M.edge x) (lit o M x) B m) true (sideRoot M.edge x,q) := by
  let p := fun i => probePath i o ++ [true]
  obtain ⟨t,n,v⟩ := ranked_scheme _ (bit_printable Z p B m pos) (true,q)
  refine ⟨t,n,fun X M x => (v X M x).trans ?_⟩
  have bits (y : SidePoint M.edge x) :
      lit o M x y = lamp p M (locate x y.val).1 (locate x y.val).2 := by
    funext i
    unfold lit serialBits
    cases y.val <;> rfl
  refine embed (H := runScheme (bitScheme Z p B m) M) (mixed_bound _ _ _ _)
    (place x) (place_inj _ _) ?_ (sideRoot M.edge x,q)
  rintro ⟨z,r⟩ P
  dsimp only [mixed,runScheme,bitScheme,place]
  rw [bits]
  apply iff_of_eq
  apply congrArg (B.delta _ _)
  funext a
  exact propext (place_step x z a.1 (m a) (fun y => P (color J a.2.2) (y.1,y.2,a.2.1)))

end SerialProof
end Index
