module
public import Index.ClockPairs
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1500000
variable {J K G : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}

variable {D Y : Type}
def clearRows (s : SignalsAt X A D) :=
  ∀ (i : Bool) z a b, s z (.inr (i,a)) → s z (.inr (i,b)) → a = b

def checksRows (J : Band) (Z : Type) (o : List (Bit A D)) (P : Condition A D) :=
  ∃ t : Probe J Z, Green t ∧
    ∀ (X : Type) (M : LampFrame Z X) (x : X), FullEdges M.edge →
      (clearRows (SerialProof.lit o M x) →
        (interp M t Empty.elim x ↔ P (reachableSide M.edge x) (sideRoot M.edge x) (SerialProof.lit o M x)))

theorem track_query [Fintype A] [Fintype D] [Fintype Q] (Z : Type)
    (o : List (Bit A D)) (j : Y → Bit A D) (B : Test J Y Q) (b : SerialProof.Mode J Q) (q : Q)
    (un : ∀ {X : Type} (s : SignalsAt X A D), clearRows s →
      ∀ z a t, s z (j a) → s z (j t) → a = t) :
    checksRows J Z o (readsTrack j B b q) := by
  let P := fun s : Bit A D → Prop => ∃ y, s (j y)
  obtain ⟨p,n,u⟩ := side_formula Z o (everywhere J P) () (fun _ => false)
    (fun _ _ _ h _ w => ⟨w.1.imp (fun _ => h _),w.2⟩)
  obtain ⟨t,m,v⟩ := side_formula Z o _ q b (guess_positive j B)
  refine ⟨.conj p t,⟨⟨n.1,m.1⟩,n.2,m.2⟩,fun X M x _ a => ?_⟩
  change (interp M p Empty.elim x ∧ interp M t Empty.elim x) ↔ _
  rw [u,v,all_nodes (reaches_side _ _)]
  constructor
  · rintro ⟨g,h⟩
    unfold P at g
    choose l k using g
    rw [guess_eq _ _ _ B b l k (un _ a)] at h
    exact ⟨l,k,h⟩
  · rintro ⟨l,k,h⟩
    exact ⟨fun y => ⟨_,k y⟩,by rw [guess_eq _ _ _ B b l k (un _ a)]; exact h⟩

theorem separate_query [Fintype A] [Fintype D] [Fintype Q] (Z : Type)
    (o : List (Bit A D)) (B : Test K Y Q) (q : Q) (letter : D → Y)
    (row : D → Advice K Q) (i : Bool) {c : Pair J true}
    (adj : color J c.high = color J c.low+1) :
    checksRows J Z o (separateAdvice B q letter row i) := by
  let j := fun y : D => (Sum.inr (i,y) : Bit A D)
  let P := fun s : Bit A D → Prop => ∃ y, s (j y) ∧ (row y q).1
  obtain ⟨a,r,v⟩ := side_formula Z o (letter_test J P) () (fun _ => true)
    (fun _ _ _ h _ ⟨y,w,k⟩ => ⟨y,h _ w,k⟩)
  obtain ⟨p,n,u⟩ := track_query Z o j (traceTest B letter row c) (fun _ => false)
    none (fun _ h => h i)
  refine ⟨.conj a p,⟨⟨r.1,n.1⟩,r.2,n.2⟩,fun X M x h e => ?_⟩
  change (interp M a Empty.elim x ∧ interp M p Empty.elim x) ↔ _
  rw [v,u X M x h e,one_step (mixed_bound _ _ _ _)]
  constructor
  · rintro ⟨⟨y,k,w⟩,l,m,t⟩
    have d := e i _ y _ k (m _)
    subst y
    exact ⟨l,m,(serial_trace_exact (letter := letter) (row := row) (t := l)
      (reaches_side _ _) adj).mpr ⟨w,t⟩⟩
  · rintro ⟨l,m,t⟩
    obtain ⟨w,k⟩ := (serial_trace_exact (letter := letter) (row := row) (t := l)
      (B := B) (q := q) (reaches_side _ _) adj).mp t
    exact ⟨⟨_,m _,w⟩,l,m,k⟩

variable [Fintype D] (o : List (Bit A D)) (p : D → Claims) (i : Bool)

theorem inspect_exact (M : LampFrame Z X) (x : X)
    (ex : clearRows (SerialProof.lit o M x)) (t : SidePoint M.edge x → D)
    (h : ∀ y, SerialProof.lit o M x y (.inr (i,t y))) (r : Check) (z : SidePoint M.edge x) :
    interp M (J := J) (inspectCheck o p i r (locate x z.val).2) Empty.elim (locate x z.val).1 ↔
      SerialProof.holds (reachableSide M.edge x) (p ∘ t) r z := by
  induction r generalizing z with
  | flag r =>
    rw [inspectCheck,inspectFlag,many_some]
    have eq (y : D) : interp M (J := J)
        (nest true (route (locate x z.val).2 (probePath (.inr (i,y)) o ++ [true])) (.atom Prod.snd))
        Empty.elim (locate x z.val).1 ↔ SerialProof.lit o M x z (.inr (i,y)) := by
      rw [nest_eval]
      unfold SerialProof.lit serialBits
      cases z.val <;> rfl
    simp only [Finset.mem_toList,Finset.mem_filter,Finset.mem_univ,true_and,eq]
    exact ⟨fun ⟨y,v,w⟩ => show r (p (t z)) from (ex i z y _ w (h z)) ▸ v,fun v => ⟨_,v,h z⟩⟩
  | both _ _ f g => exact and_congr (f z) (g z)
  | either _ _ f g => exact or_congr (f z) (g z)
  | step r f =>
    let P := fun y : X × Bool => interp M (J := J) (inspectCheck o p i r y.2) Empty.elim y.1
    rw [inspectCheck,nest_eval]
    refine (place_step x z false false P).symm.trans ?_
    exact forall_congr' (fun y => imp_congr_right (fun _ => f y))

end OrderedGraph
end Index
