module
public import Index.SerialSkeleton
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {V B : Type} {R : B → B → Prop}

abbrev Feed (J K : Band) (B : Type) := Channels → Mu K Bool (Letter (up J) × B) Empty

def sampleAt (M : Frame Bool (Letter (up J) × B) X) (H : Feed J K B) : Frame Bool (Notice J) X :=
  ⟨fun y => ((M.label y).1,fun i => interp M (H i) Empty.elim y),slotEdges M.edge⟩

noncomputable def readAtom (H : Feed J K B) (f : Notice J → Bool) :
    Mu K Bool (Letter (up J) × B) V :=
  many true (fun a => Mu.conj (.atom (fun z => decide (z.1 = a)))
    (positiveDNF (fun i => liftVar Empty.elim (H i)) (fun s => f (a,s) = true)))
    Finset.univ.toList

theorem read_atom_ready (H : Feed J K B) (f : Notice J → Bool) (r : V → Color K)
    (n : ∀ i, Ready Empty.elim (varyBit R) (H i)) :
    Ready r (varyBit R) (readAtom H f) := by
  apply many_ready
  intro a
  have d := dnf_ready (fun i => liftVar (Empty.elim : Empty → V) (H i))
    (fun s => f (a,s) = true) (r := r)
    (fun i => lift_ready _ _ _ _ (n i) (fun z => z.elim))
  exact ⟨⟨trivial,d.1⟩,fun _ _ h w =>
    decide_eq_true (h.1.symm.trans (of_decide_eq_true w)),d.2⟩

theorem read_atom_free (H : Feed J K B) (f : Notice J → Bool) (v : V) :
    ¬ (readAtom H f).free v := by
  have no {I : Type} (p : I → Mu K Bool (Letter (up J) × B) V) (l : List I)
      (b : Bool) (h : ∀ i, ¬ (p i).free v) : ¬ (many b p l).free v := by
    induction l with
    | nil => exact id
    | cons i l ih => cases b <;> exact fun u => u.elim (h i) ih
  apply no
  intro a
  apply not_or.mpr
  refine ⟨id,?_⟩
  unfold positiveDNF
  apply no
  intro s
  apply no
  intro i u
  obtain ⟨z,_⟩ := lift_free _ _ _ u
  exact z.elim

theorem read_atom_eval (H : Feed J K B) (f : Notice J → Bool)
    (m : respects rises f) (M : Frame Bool (Letter (up J) × B) X)
    (e : Valuation V X) (x : X) :
    interp M (readAtom H f) e x ↔ f ((sampleAt M H).label x) = true := by
  have a (t : Letter (up J)) : ∀ s u : Channels → Prop, (∀ i, s i → u i) →
      f (t,s) = true → f (t,u) = true :=
    fun _ _ h => m _ _ ⟨rfl,h⟩
  have b : e ∘ Empty.elim = (Empty.elim : Valuation Empty X) := funext fun v => v.elim
  simp only [readAtom,many_some,Finset.mem_toList,Finset.mem_univ,true_and,interp,
    OrderHom.coe_mk,decide_eq_true_eq,dnf_exact M e x _ _ (a _),lift_interp,b,exists_eq_left']
  rfl

noncomputable def insertQueries (H : Feed J K B) :
    {V : Type} → Mu K Bool (Notice J) V → Mu K Bool (Letter (up J) × B) V
  | _,.atom f => readAtom H f
  | _,.var v => .var v
  | _,.conj p q => .conj (insertQueries H p) (insertQueries H q)
  | _,.disj p q => .disj (insertQueries H p) (insertQueries H q)
  | _,.dia d p => .dia false (.dia d (insertQueries H p))
  | _,.box d p => .box false (.box d (insertQueries H p))
  | _,.bind c p => .bind c (insertQueries H p)

theorem insert_free (H : Feed J K B) (p : Mu K Bool (Notice J) V) (v : V) :
    (insertQueries H p).free v ↔ p.free v := by
  induction p with
  | atom f => exact iff_of_false (read_atom_free _ _ _) id
  | var => rfl
  | conj _ _ i j | disj _ _ i j => exact or_congr (i _) (j _)
  | dia _ _ i | box _ _ i | bind _ _ i => exact i _

theorem insert_ready (H : Feed J K B) (n : ∀ i, Ready Empty.elim (varyBit R) (H i))
    (p : Mu K Bool (Notice J) V) (r : V → Color K) (m : p.ranked r) :
    Ready r (varyBit R) (insertQueries H p) := by
  induction p with
  | atom f => exact read_atom_ready _ _ _ n
  | var => exact ⟨trivial,trivial⟩
  | conj _ _ i j | disj _ _ i j =>
    exact ⟨⟨(i r m.1).1,(j r m.2).1⟩,(i r m.1).2,(j r m.2).2⟩
  | dia _ _ i | box _ _ i => exact i _ m
  | bind c p i =>
    obtain ⟨a,d⟩ := i _ m.2
    exact ⟨⟨fun v h => m.1 v ((insert_free _ _ _).mp h),a⟩,d⟩

theorem slot_at (e : Edges X) (d : Bool) (x y : X) :
    slotEdges e d x y ↔ ∃ z, e false x z ∧ e d z y := by
  simp [slotEdges,endpoints]

theorem insert_eval (H : Feed J K B) (p : Mu K Bool (Notice J) V)
    (m : p.positive rises) (M : Frame Bool (Letter (up J) × B) X) (e : Valuation V X) :
    interp M (insertQueries H p) e = interp (sampleAt M H) p e := by
  induction p with
  | atom f => exact funext fun x => propext (read_atom_eval H f m M e x)
  | var => rfl
  | conj _ _ i j | disj _ _ i j =>
    simp only [insertQueries,interp,OrderHom.coe_mk,i m.1,j m.2]
    rfl
  | dia d p i =>
    funext x
    apply propext
    change (∃ y, M.edge false x y ∧ ∃ z, M.edge d y z ∧ interp M (insertQueries H p) e z) ↔
      ∃ z, slotEdges M.edge d x z ∧ interp (sampleAt M H) p e z
    simp only [i m,slot_at]
    exact ⟨fun ⟨y,h,z,r,v⟩ => ⟨z,⟨y,h,r⟩,v⟩,fun ⟨z,⟨y,h,r⟩,v⟩ => ⟨y,h,z,r,v⟩⟩
  | box d p i =>
    funext x
    apply propext
    change (∀ y, M.edge false x y → ∀ z, M.edge d y z → interp M (insertQueries H p) e z) ↔
      ∀ z, slotEdges M.edge d x z → interp (sampleAt M H) p e z
    simp only [i m,slot_at]
    exact ⟨fun a z ⟨y,h,r⟩ => a y h z r,fun a y h z r => a z ⟨y,h,r⟩⟩
  | bind c p i =>
    change muFix _ (bindMap (interp M (insertQueries H p)) e) =
      muFix _ (bindMap (interp (sampleAt M H) p) e)
    exact congrArg (muFix _) (OrderHom.ext _ _ (funext fun U => i m (extendEnv e U)))

end SerialProof
end Index

