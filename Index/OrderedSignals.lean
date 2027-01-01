module
public import Index.OrderedRead
public import Index.OrderedPairs
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

variable {D : Type} (T : SideTests X (Ink K W) D) (s : X → Line K W D)

theorem clear_of_good (h : ¬ Bad s) : clearRows s :=
  fun i y a b p q => Classical.byContradiction (fun n => h ⟨y,.inr ⟨i,a,b,p,q,n⟩⟩)

theorem fault_query [Fintype W] [Fintype D] (Z : Type) (J : Band)
    (o : List (Cost.Port K W D)) :
    ∃ t : Probe J Z, Green t ∧ ∀ (X : Type) (M : LampFrame Z X) (x : X),
      interp M t Empty.elim x ↔ Bad (SerialProof.lit o M x) := by
  apply search_query Z J o conflict
  rintro _ _ h (⟨a,b,l,k,n⟩|⟨i,a,b,l,k,n⟩)
  · exact Or.inl ⟨a,b,h _ l,h _ k,n⟩
  · exact Or.inr ⟨i,a,b,h _ l,h _ k,n⟩

theorem mismatch_query [Fintype W] [Fintype D] (Z : Type) (J : Band)
    (o : List (Cost.Port K W D)) (f : D → Ink K W) (i : Bool) :
    ∃ t : Probe J Z, Green t ∧ ∀ (X : Type) (M : LampFrame Z X) (x : X),
      interp M t Empty.elim x ↔ ∃ y a b, supports (SerialProof.lit o M x y) a ∧
        Cost.mark (SerialProof.lit o M x y) i b ∧ ¬ below a (f b) := by
  apply search_query Z J o (fun s => ∃ a b, supports s a ∧ Cost.mark s i b ∧ ¬ below a (f b))
  exact fun _ _ h ⟨a,b,r,k,n⟩ => ⟨a,b,supports_grow h _ r,h _ k,n⟩

theorem project_good {V : Bool → (X → Ink K W) → Prop}
    (sound : ∀ i t, T.correct i t → V i (T.letter i ∘ t))
    {l : X → Ink K W} (a : Best s l) (b : certificates T s) (i : Bool)
    (m : ¬ mismatch T s i) : ∃ z, V i z ∧ ∀ y, below (l y) (z y) := by
  obtain ⟨t,h,u⟩ := b i
  exact ⟨_,sound i t u,fun y => Classical.byContradiction
    (fun n => m ⟨y,_,_,(a y).1,h y,n⟩)⟩

theorem signal_good {U : Page K W → Prop} {V : Bool → Page K W → Prop}
    (m : FullEdges e) (x : X) (nm : NoMeet U V)
    (sub : ∀ l, T.base l → ∀ t, Resolution e x t → U (l ∘ t))
    (sound : ∀ i t, T.correct i t → guaranteed V e x i (T.letter i ∘ t)) :
    GoodReport (signals T s) := by
  rintro ⟨l,a,u⟩ b
  apply or_iff_not_imp_left.mpr
  intro f
  by_contra g
  obtain ⟨y,h,r⟩ := project_good T s sound a b false f
  obtain ⟨z,k,v⟩ := project_good T s sound a b true g
  obtain ⟨t,p⟩ := pick_tree m x
  exact nm _ _ _ (sub l u t p) (h _ p) (k _ p) (fun _ => r _) (fun _ => v _)

def IncreasingOn (P : (X → Ink K W) → Prop) :=
  ∀ l t, (∀ y, below (l y) (t y)) → P l → P t

theorem mixed_grow {B : Test J (Ink K W) Q} (ord : OrderedTest below B)
    (b : SerialProof.Mode J Q) (e : Edges X) (x : X) (q : Q) :
    IncreasingOn (fun l => Win (mixed e l B b) true (x,q)) :=
  fun _ _ h => increasing (fun z _ => ord _ _ _ (h z.1) _)

theorem signal_accurate {V Y : Bool → (X → Ink K W) → Prop}
    (cover : Covers T.base (fun i l => T.base l ∧ V i l) Y)
    (inc : IncreasingOn T.base) (ord : ∀ i, IncreasingOn (Y i))
    (sound : ∀ i t, T.correct i t → V i (T.letter i ∘ t)) :
    Accurate (signals T s) (fun i => readAt (Y i) s) := by
  constructor
  · rintro ⟨l,a,u⟩ _
    obtain ⟨i,h⟩ := (cover.1 _).mp u
    exact ⟨i,l,a,h⟩
  · rintro ⟨l,a,u⟩ b i n
    obtain ⟨z,h,r⟩ := project_good T s sound a b i n
    have no := (cover.2 i z ⟨inc _ _ r u,h⟩).2
    have eq (j) (k : readAt (Y j) s) : j = i := by
      by_contra ne
      have p : j = !i := by cases j <;> cases i <;> first | rfl | contradiction
      subst j
      obtain ⟨t,w,v⟩ := k
      exact no (ord _ t z (fun y => ink_trans _ _ _ ((a y).2 _ (w y).1) (r y)) v)
    obtain ⟨j,k⟩ := (cover.1 _).mp u
    have q : readAt (Y j) s := ⟨_,a,k⟩
    exact fun b => ⟨eq b,fun g => ((eq j q).trans g.symm) ▸ q⟩

end OrderedGraph
end Index
