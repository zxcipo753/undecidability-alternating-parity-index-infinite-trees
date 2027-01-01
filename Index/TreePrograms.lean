module
public import Index.TreeBound
@[expose] public section
namespace Index
namespace Effective

def words (l : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => l.flatMap fun a => (words l n).map (a :: ·)

theorem words_rec : Primrec₂ words := by
  have h : Primrec₂ (fun (l : List ℕ) (p : ℕ × List (List ℕ)) =>
      l.flatMap fun a => p.2.map (a :: ·)) := by
    unfold Primrec₂
    program
  apply (Primrec.nat_rec (.const [[]]) h).of_eq
  intro l n
  induction n with
  | zero => rfl
  | succ n ih => simp only [words]; rw [← ih]

theorem in_words {l r : List ℕ} (h : ∀ a ∈ r, a ∈ l) : r ∈ words l r.length := by
  induction r with
  | nil => simp [words]
  | cons a r ih =>
    rw [List.length_cons,words]
    exact List.mem_flatMap.mpr ⟨a,h a List.mem_cons_self,List.mem_map.mpr
      ⟨_,ih (fun x hx => h x (List.mem_cons_of_mem _ hx)),rfl⟩⟩

abbrev Graph := ℕ × ℕ × (List ℕ × List ℕ) × List ℕ

def graphs (m n : ℕ) : List Graph :=
  let r := words (List.range n) n
  cross [n-1] (cross (List.range n) (cross (cross r r) (words (List.range m) n)))

theorem graphs_rec (m : ℕ) : Primrec (graphs m) := by
  change Primrec (fun n => graphs m n)
  unfold graphs
  dsimp only
  program
  all_goals exact words_rec.comp (by program) (by program)

abbrev World (g : Graph) := Fin (g.1+1)
def firstWorld (g : Graph) : World g := boundedIndex _ (Nat.succ_pos _) g.2.1

def nextId (g : Graph) (i : ℕ) (d : Bool) :=
  ((bif d then g.2.2.1.2 else g.2.2.1.1)[i]?.getD 0) % (g.1+1)

def nextWorld (g : Graph) (i : World g) (d : Bool) : World g :=
  ⟨nextId g i.val d,Nat.mod_lt _ (Nat.succ_pos _)⟩

variable {A Q : Type} {J : Band}

def letterId (al : Listing A) (a : A) := (stateNumber al a).val
def alphabet (al : Listing A) := al.states.map (letterId al)

def label (al : Listing A) (a : A) (g : Graph) (i : World g) :=
  al.states[g.2.2.2[i.val]?.getD 0]?.getD a

def labelId (l : List ℕ) (d : ℕ) (g : Graph) (i : ℕ) :=
  l[g.2.2.2[i]?.getD 0]?.getD d

theorem label_id (al : Listing A) (a : A) (g : Graph) (i : World g) :
    labelId (alphabet al) (letterId al a) g i.val = letterId al (label al a g i) := by
  simp only [alphabet,labelId,label,List.getElem?_map]
  cases al.states[g.2.2.2[i.val]?.getD 0]? <;> rfl

def unfoldGraph (al : Listing A) (a : A) (g : Graph) : Tree A :=
  label al a g ∘ sprout (firstWorld g) (fun _ => nextWorld g)

theorem graph_complete (al : Listing A) (a : A) (n : ℕ) (t : Tree A) (h : Generated (Fin n) t) :
    ∃ g ∈ graphs al.states.length n, unfoldGraph al a g = t := by
  cases n with
  | zero => obtain ⟨q,_⟩ := h; exact q.elim0
  | succ n =>
    obtain ⟨q,f,b,rfl⟩ := h
    let row := fun d => List.ofFn fun i => (f i d).val
    let letters := List.ofFn fun i => letterId al (b i)
    let g : Graph := (n,q.val,(row false,row true),letters)
    have rows : ∀ d, row d ∈ words (List.range (n+1)) (n+1) := by
      intro d
      have ok : ∀ z ∈ row d, z ∈ List.range (n+1) := by
        intro z hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        exact List.mem_range.mpr (f i d).isLt
      simpa [row] using in_words ok
    have labs : letters ∈ words (List.range al.states.length) (n+1) := by
      have ok : ∀ z ∈ letters, z ∈ List.range al.states.length := by
        intro z hz
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
        exact List.mem_range.mpr (stateNumber al (b i)).isLt
      simpa [letters] using in_words ok
    refine ⟨g,?_,?_⟩
    · simp only [graphs,g,mem_cross,Nat.add_sub_cancel,List.mem_singleton,List.mem_range]
      exact ⟨trivial,q.isLt,⟨rows false,rows true⟩,labs⟩
    have eq : firstWorld g = q := bounded_index _ q
    have step : nextWorld g = f := by
      funext i d
      apply Fin.ext
      have hi : i.val < n+1 := i.isLt
      cases d <;> simp only [nextWorld,nextId,g,row,Bool.cond_false,Bool.cond_true,
        List.getElem?_ofFn,dite_eq_left hi,Option.getD_some] <;> exact Nat.mod_eq_of_lt (f i _).isLt
    have lb : label al a g = b := by
      funext i
      have hi : i.val < n+1 := i.isLt
      simp only [label,g,letters,List.getElem?_ofFn,dite_eq_left hi,Option.getD_some,letterId]
      rw [List.getElem?_eq_getElem (stateNumber al _).isLt]
      exact state_number _ _
    unfold unfoldGraph
    exact congrArg₂ (fun y z => y ∘ z) lb (congrArg₂ sprout eq (funext fun _ => step))

def finiteRun (B : Test J A Q) (g : Graph) (a : World g → A) : Arena (World g × Q) where
  step s P := B.delta s.2 (a s.1) fun z =>
    P (color J z.2.2) (nextWorld g s.1 z.1,z.2.1)
  mono _ _ _ h := B.mono _ _ _ _ (fun _ => h _ _)

theorem transient {X Y : Type} {G : Arena X} {H : Arena Y} {d : ℕ}
    (cap : Bounded H d) (f : X → Y)
    (h : ∀ u (P : Val Y), G.step u (fun k v => P k (f v)) ↔ H.step (f u) P)
    (x : X) : Win G true x ↔ Win H true (f x) := by
  have both : ∀ b, Win H b (f x) → Win G b x := by
    rintro b ⟨R,m⟩
    refine ⟨⟨fun y => R.dom (f y),fun y k z => R.edge (f y) k (f z),?_,
      fun _ _ _ => R.stay _ _ _,fun p => R.parity (f ∘ p)⟩,m⟩
    intro u a
    have hu := R.play _ a
    cases b
    · exact fun z => hu ((h u _).mp z)
    · exact (h u _).mpr hu
  exact ⟨fun w => (determined cap (f x)).resolve_right (fun r => excludes w (both false r)),
    both true⟩

theorem finite_cap (B : Test J A Q) (g : Graph) (a : World g → A) :
    Bounded (finiteRun B g a) (J.lo+J.width) :=
  fun _ _ _ h => B.mono _ _ _ _ (fun z => h _ (Nat.add_lt_add_left z.2.2.isLt _) _)

theorem finite_iff (B : Test J A Q) (q : Q) (al : Listing A) (a : A) (g : Graph) :
    Accept B q (unfoldGraph al a g) ↔
      Win (finiteRun B g (label al a g)) true (firstWorld g,q) :=
  transient (G := run B (unfoldGraph al a g)) (finite_cap B g (label al a g))
    (fun s => (sprout (firstWorld g) (fun _ => nextWorld g) s.1,s.2))
    (fun _ _ => Iff.rfl) ([],q)

end Effective
end Index
