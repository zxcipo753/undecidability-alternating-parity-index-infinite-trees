module
public import Index.Blocks
public import Index.Decoder
public import Mathlib.Data.Fintype.Sum
@[expose] public section
namespace Index
open scoped Classical
open Mark
variable {J : Band} {A D K Q : Type}

def hub (a : Letter J) (games : K → Board J) : List K → Board J
  | [] => fun _ => a
  | i::l => joinAt a (games i) (hub a games l)

noncomputable def probe (i : K) : List K → Board J → Board J
  | [], t => t
  | j::l, t => if i = j then subtree t [false] else probe i l (subtree t [true])

theorem probe_hub (a : Letter J) (games : K → Board J) (i : K) (l : List K) (h : i ∈ l) :
    probe i l (hub a games l) = games i := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    by_cases e : i = j
    · simp [probe,hub,e,join_children]
    · simp [probe,hub,e,join_children,ih ((List.mem_cons.mp h).resolve_left e)]

theorem hub_mono (a : Letter J) (B : Machine J Q) (x y : K → Board J)
    (m : ∀ i q, Accept B q (x i) → Accept B q (y i)) (l : List K) :
    ∀ q, Accept B q (hub a x l) → Accept B q (hub a y l) := by
  induction l with
  | nil => exact fun _ => id
  | cons i l ih =>
    intro q
    rw [hub,hub,join_exact,join_exact]
    apply B.mono
    intro z
    split
    · exact ih _
    · exact m _ _

def reindex (L : Layout A K) (f : D → A) : Layout D K :=
  ⟨L.head ∘ f,L.mid ∘ f,L.side ∘ f⟩

theorem encode_reindex (L : Layout A K) (f : D → A) (t : Tree D) :
    encode (reindex L f) t = encode L (f ∘ t) := by
  have h : ∀ w u, build (reindex L f) t u w = build L (f ∘ t) u w := by
    intro w
    induction w using List.twoStepInduction with
    | nil => intro u; rfl
    | singleton d => intro u; cases d <;> rfl
    | cons_cons d i w ih _ =>
      intro u
      cases d
      · exact ih _
      · rfl
  exact funext (fun w => h w.reverse [])

abbrev Bit (A D : Type) := A ⊕ (Bool × D)
abbrev Cell (A D : Type) := Bit A D → Prop

def tracks (s : Side A D) : Tree (Cell A D) := fun u =>
  Sum.elim (s.baseBits u) (fun z => s.certBits z.1 u z.2)

def single (D : Type) (x : A) : Cell A D := Sum.elim (x = ·) (fun _ => False)

def pad (J : Band) : Letter J := (true,base J)

variable [Fintype A] [Fintype D]

noncomputable def layout (A D : Type) [Fintype A] [Fintype D] (l h : Board J) :
    Layout (Cell A D) (Letter J) where
  head _ := pad J
  mid _ := pad J
  side x := hub (pad J) (fun i => if x i then h else l) Finset.univ.toList

noncomputable def pack (l h : Board J) (s : Side A D) : Board J :=
  encode (layout A D l h) (tracks s)

noncomputable def bitAt (t : Board J) (u : Addr) (i : Bit A D) :=
  W (probe i Finset.univ.toList (subtree t (true::slot u)))

noncomputable def unpack (A D : Type) [Fintype A] [Fintype D] (t : Board J) : Side A D :=
  ⟨fun u a => bitAt (D := D) t u (.inl a),fun i u d => bitAt (A := A) t u (.inr (i,d))⟩

theorem pack_bit {l h : Board J} (lose : ¬ W l) (win : W h) (s : Side A D) (u : Addr) (i : Bit A D) :
    bitAt (pack l h s) u i ↔ tracks s u i := by
  unfold bitAt pack
  rw [encode_side]
  simp only [layout,probe_hub _ _ _ _ (by simp : i ∈ Finset.univ.toList)]
  split <;> simp_all

theorem unpack_pack {l h : Board J} (lose : ¬ W l) (win : W h) (s : Side A D) :
    unpack A D (pack l h s) = s := by
  cases s with
  | mk x y =>
    unfold unpack
    congr 1
    · funext u i
      exact propext (pack_bit lose win ⟨x,y⟩ u (.inl i))
    · funext b u i
      exact propext (pack_bit lose win ⟨x,y⟩ u (.inr (b,i)))

theorem pack_mono (B : Machine J Q) {l h : Board J}
    (pair : ∀ q, Accept B q l → Accept B q h) (s t : Side A D) (m : Extends s t)
    (q : Q) : Accept B q (pack l h s) → Accept B q (pack l h t) := by
  unfold pack
  rw [← collapse_exact,← collapse_exact]
  apply increasing
  rintro ⟨u,r⟩ P
  refine collapse_mono B (layout A D l h) (tracks s u) (tracks t u) rfl rfl ?_ r (exits J u P)
  apply hub_mono
  intro i z
  have inc : tracks s u i → tracks t u i := by
    cases i with
    | inl a => exact m.1 u a
    | inr b => exact m.2 b.1 u b.2
  by_cases a : tracks s u i
  · simp only [ite_eq_left a,ite_eq_left (inc a)]; exact id
  · simp only [ite_eq_right a]
    split
    · exact pair z
    · exact id

theorem bare_test [Fintype Q] (B : Machine J Q) (q : Q) (l h : Board J) :
    Recognizes J (fun t : Tree A => Accept B q (pack l h (bare D t))) := by
  refine ⟨Q,inferInstance,collapse B (reindex (layout A D l h) (single D)),q,fun t => ?_⟩
  rw [collapse_exact,encode_reindex]
  rfl

variable {U : Tree A → Prop} {V : Bool → Tree A → Prop}

noncomputable def decoder (U : Tree A → Prop) (C : Certificates A D V) (t : Board J) : Value :=
  decode U C (unpack A D t)

-- The same marker pair works for all states, and one common pair of
-- certificate trees suffices for all three sides containing certificates.
theorem four_sides {I : Type} [Fintype I] {S : I → Type} [∀ i, Fintype (S i)]
    (C : Certificates A D V) (sub : ∀ i x, V i x → U x)
    (dis : ∀ x, V false x → ¬ V true x) (test : Recognizes J U) (no : ¬ Feasible J U V)
    (B : ∀ i, Machine J (S i)) :
    ∃ s : Mark → Board J, (∀ m, decoder U C (s m) = .letter m) ∧
      ∀ m, Lower m → ∀ i j q, Accept (B j) q (s m) → Accept (B j) q (s (force i)) := by
  obtain ⟨l,h,lose,win,pair⟩ := simultaneous B
  let obs := fun (z : Sigma S) (s : Side A D) => Accept (B z.1) z.2 (pack l h s)
  obtain ⟨s,eq,le⟩ := four_tracks C sub dis test no obs
    (fun z x y m => pack_mono _ (pair z.1) x y m z.2)
    (fun z => bare_test (B z.1) z.2 l h)
  refine ⟨fun m => pack l h (s m),?_,fun m a i j q => le m a i ⟨j,q⟩⟩
  intro m
  unfold decoder
  rw [unpack_pack lose win]
  exact eq m

end Index
