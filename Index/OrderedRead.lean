module
public import Index.OrderedTracks
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

variable {D : Type}
def Bad (s : X → Line K W D) := ∃ z, conflict (s z)
def Best (s : X → Line K W D) (t : X → Ink K W) :=
  ∀ z, supports (s z) (t z) ∧ ∀ a, supports (s z) a → below a (t z)

def readAt (P : (X → Ink K W) → Prop) (s : X → Line K W D) :=
  ∃ t, Best s t ∧ P t

def certificates (T : SideTests X (Ink K W) D) (s : X → Line K W D) :=
  ∀ i, ∃ w, (∀ y, Cost.mark (s y) i (w y)) ∧ T.correct i w

def mismatch (T : SideTests X (Ink K W) D) (s : X → Line K W D) (i : Bool) :=
  ∃ y a b, supports (s y) a ∧ Cost.mark (s y) i b ∧ ¬ below a (T.letter i b)

def signals (T : SideTests X (Ink K W) D) (s : X → Line K W D) : Report :=
  ⟨readAt T.base s,certificates T s,mismatch T s⟩

noncomputable def display (T : SideTests X (Ink K W) D) (s : X → Line K W D) : Value :=
  if Bad s then .top else reply (signals T s)

theorem supports_grow {s t : Line K W D} (h : grows s t) (a) : supports s a → supports t a := by
  cases a
  · exact h _
  · exact fun l => ⟨h _ l.1,fun i w => h _ (l.2 i w)⟩

theorem maximum_read {s : X → Line K W D} (n : ¬ Bad s)
    (h : ∀ z, ∃ a, supports (s z) a) : ∃ t, Best s t := by
  choose x e using h
  have a (u) : Cost.tag (s u) (codeTag (x u)) := by
    have l := e u
    cases hw : x u <;> rw [hw] at l
    · exact l
    · exact l.1
  refine ⟨fun u => merged (s u) (codeTag (x u)),fun u => ?_⟩
  dsimp only
  generalize hy : codeTag (x u) = b
  have l := hy ▸ a u
  have uniq : ∀ c, Cost.tag (s u) c → c = b :=
    fun c r => Classical.byContradiction (fun z => n ⟨u,.inl ⟨c,b,r,l,z⟩⟩)
  cases b with
  | none =>
    refine ⟨⟨l,fun _ => id⟩,?_⟩
    rintro (j|S) m
    · cases uniq (some j) m
    · exact m.2
  | some y =>
    refine ⟨l,?_⟩
    rintro (j|S) m
    · exact Option.some.inj (uniq _ m)
    · cases uniq none m.1

theorem read_query [Fintype W] [Fintype D] [Fintype Q] (Z : Type)
    (o : List (Cost.Port K W D)) (B : Test J (Ink K W) Q) (q : Q) (b : SerialProof.Mode J Q)
    (ord : OrderedTest below B) :
    ∃ t : Probe J Z, Green t ∧ ∀ (X : Type) (M : LampFrame Z X) (x : X),
      ¬ Bad (SerialProof.lit o M x) →
      (interp M t Empty.elim x ↔ readAt (fun l =>
        Win (mixed (reachableSide M.edge x) l B b) true (sideRoot _ x,q)) (SerialProof.lit o M x)) := by
  let P := fun s : Line K W D => ∃ a, supports s a
  obtain ⟨p,n,u⟩ := side_formula Z o (everywhere J P) () (fun _ => false)
    (fun _ _ _ h _ w => ⟨w.1.imp (supports_grow h),w.2⟩)
  obtain ⟨t,m,v⟩ := side_formula Z o (grab supports B) q b
    (fun _ _ _ h _ z => z.imp (fun a => And.imp (supports_grow h a) id))
  refine ⟨.conj p t,green_and n m,fun X M x a => ?_⟩
  change (interp M p Empty.elim x ∧ interp M t Empty.elim x) ↔ _
  rw [u,v,all_nodes (reaches_side _ _)]
  have sim (l) (w : Best (SerialProof.lit o M x) l) :
      mixed (reachableSide M.edge x) (SerialProof.lit o M x) (grab supports B) b =
      mixed (reachableSide M.edge x) l B b := by
    have eq : ∀ y r P, (grab supports B).delta r (SerialProof.lit o M x y) P =
        B.delta r (l y) P := fun y _ _ => propext
      ⟨fun ⟨_,g,h⟩ => ord _ _ _ ((w y).2 _ g) _ h,fun h => ⟨_,(w y).1,h⟩⟩
    simp only [mixed,eq]
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨l,k⟩ := maximum_read a g
    rw [sim _ k] at h
    exact ⟨l,k,h⟩
  · rintro ⟨l,k,h⟩
    exact ⟨fun y => ⟨_,(k y).1⟩,by rw [sim _ k]; exact h⟩

end OrderedGraph
end Index
