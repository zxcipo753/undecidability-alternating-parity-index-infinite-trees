module
public import Index.SerialBridge
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {D V : Type}
structure Palette (J K : Band) where
  f : Color J → Color K
  le : ∀ c d, c ≤ d → f c ≤ f d
  sign : ∀ c, EvenP (color K (f c)) = EvenP (color J c)

def same (J : Band) : Palette J J := ⟨id,fun _ _ => id,fun _ => rfl⟩
def first (J : Band) : Palette J (larger J) := ⟨keep J,fun _ _ h => h,fun _ => rfl⟩
def next (J : Band) : Palette (up J) (larger J) :=
  ⟨bump J,fun _ _ h => Nat.add_le_add_right h 1,fun c => by
    apply congrArg EvenP; simp only [color,up,bump,larger]; omega⟩
def second (J : Band) : Palette J (larger (up J)) :=
  ⟨plusTwo J,fun _ _ h => Nat.add_le_add_right h 1,fun c => by
    rw [two_more,parity_succ,parity_succ,Bool.not_not]⟩
def twice (J : Band) : Palette J (up (up J)) :=
  ⟨id,fun _ _ h => h,fun c => by
    have eq : color (up (up J)) c = color J c + 2 := by simp only [color,up]; omega
    exact (congrArg EvenP eq).trans (by rw [parity_succ,parity_succ,Bool.not_not])⟩

variable (s : Palette J K) (H : (A → Bool) → Mu K Bool D Empty)

def paint : {V : Type} → Mu J Bool A V → Mu K Bool D V
  | _,.atom f => liftVar Empty.elim (H f)
  | _,.var v => .var v
  | _,.conj p q => .conj (paint p) (paint q)
  | _,.disj p q => .disj (paint p) (paint q)
  | _,.dia d p => .dia d (paint p)
  | _,.box d p => .box d (paint p)
  | _,.bind c p => .bind (s.f c) (paint p)

theorem paint_free (p : Mu J Bool A V) (x : V) (h : (paint s H p).free x) : p.free x := by
  induction p with
  | atom f =>
    obtain ⟨v,_⟩ := lift_free _ _ _ h
    exact v.elim
  | var => exact h
  | conj _ _ i j | disj _ _ i j => exact Or.imp (i _) (j _) h
  | dia _ _ i | box _ _ i | bind _ _ i => exact i _ h

theorem eq_pos (p : Mu J Bool A V) : p.positive Eq := by
  induction p with
  | atom => exact fun _ _ g => by rw [g]; exact id
  | var => trivial
  | conj _ _ i j | disj _ _ i j => exact ⟨i,j⟩
  | dia _ _ i | box _ _ i | bind _ _ i => exact i

theorem paint_rank (p : Mu J Bool A V) (R : A → A → Prop)
    (h : ∀ f, respects R f → (H f).ranked Empty.elim)
    (r : V → Color J) (n : Ready r R p) : (paint s H p).ranked (s.f ∘ r) := by
  induction p with
  | atom f =>
    have eq := eq_pos (H f)
    exact (lift_ready (H f) Empty.elim _ (s.f ∘ r) ⟨h f n.2,eq⟩ (fun x => x.elim)).1
  | var => trivial
  | conj _ _ i j | disj _ _ i j => exact ⟨i _ ⟨n.1.1,n.2.1⟩,j _ ⟨n.1.2,n.2.2⟩⟩
  | dia _ _ i | box _ _ i => exact i _ n
  | bind c p i =>
    have v : extendEnv (s.f ∘ r) (s.f c) = s.f ∘ extendEnv r c := by
      funext x; cases x <;> rfl
    refine ⟨fun x g => s.le _ _ (n.1.1 x (paint_free s H p _ g)),?_⟩
    rw [v]
    exact i _ ⟨n.1.2,n.2⟩

theorem paint_eval (M : Frame Bool D X) (l : X → A) (R : A → A → Prop)
    (h : ∀ f, respects R f → ∀ x, interp M (H f) Empty.elim x ↔ f (l x) = true)
    (p : Mu J Bool A V) (m : p.positive R) (e : Valuation V X) :
    interp M (paint s H p) e = interp (⟨l,M.edge⟩ : Frame Bool A X) p e := by
  induction p with
  | atom f =>
    rw [paint,lift_interp,show e ∘ Empty.elim = (Empty.elim : Valuation Empty X) from
      funext fun i => i.elim]
    exact funext fun x => propext (h f m x)
  | var => rfl
  | conj _ _ i j | disj _ _ i j =>
    simp only [paint,interp,OrderHom.coe_mk,i m.1,j m.2]
    rfl
  | dia _ _ i | box _ _ i =>
    simp only [paint,interp,OrderHom.coe_mk,i m]
    rfl
  | bind c p i =>
    simp only [paint,interp,OrderHom.coe_mk,s.sign]
    exact congrArg (muFix _) (OrderHom.ext _ _ (funext (fun U => i m (extendEnv e U))))

def reband (p : Mu J Bool A Empty) := paint s Mu.atom p

theorem reband_rank (p : Mu J Bool A Empty) (n : p.ranked Empty.elim) :
    (reband s p).ranked Empty.elim := by
  rw [show (Empty.elim : Empty → Color K) = s.f ∘ Empty.elim from funext fun i => i.elim]
  exact paint_rank s Mu.atom p Eq (fun _ _ => trivial) _ ⟨n,eq_pos p⟩

theorem reband_eval (p : Mu J Bool A Empty) (M : Frame Bool A X) :
    interp M (reband s p) Empty.elim = interp M p Empty.elim :=
  paint_eval s Mu.atom M M.label Eq (fun _ _ _ => Iff.rfl) p (eq_pos p) _

end SerialProof
end Index
