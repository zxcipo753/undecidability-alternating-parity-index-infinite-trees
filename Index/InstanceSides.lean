module
public import Index.SignalScan
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

structure Instance (J : Band) where
  u : FiniteTest (Letter J)
  v : Twins (Letter J)
  band : u.band = J
  sub : ∀ i t, language (boards J) (v i) t → language (boards J) u t
  dis : ∀ t, language (boards J) (v false) t → ¬ language (boards J) (v true) t

abbrev data (c : Instance J) := files (boards J) c.u c.v
abbrev Letters (c : Instance J) := Record (boards J) c.v
abbrev Channel (c : Instance J) := Bit (Letter J) (Letters c)
abbrev channels (c : Instance J) := marks (boards J) c.v
abbrev portsId (c : Instance J) := slotId (boards J) (v := c.v)
abbrev U (c : Instance J) := language (boards J) c.u
abbrev V (c : Instance J) (i : Bool) := language (boards J) (c.v i)
abbrev cert (c : Instance J) := evidenceSystem (views (boards J) c.v)
abbrev yes (c : Instance J) := Feasible J (U c) (V c)

def watchAt (J : Band) (x : RawTriple × ℕ) := (slotsN (boards J) x.1).idxOf x.2

theorem watch_rec (J : Band) : Primrec (watchAt J) :=
  idxP ((slots_rec _).comp .fst) .snd

def sensor (J : Band) (d : Device RawTriple) :=
  pathD (pullD d Prod.fst .fst) (watchAt J) (watch_rec J)

abbrev Interface (J : Band) (A : Type) := (c : Instance J) → Channel c → Tree A → Prop
abbrev Wired (f : Device (RawTriple × ℕ)) (ac : A → ℕ) (R : Interface J A) :=
  ∀ c, Ports (data c) (slotsN (boards J)) (portsId c) (channels c) f ac J (R c)

noncomputable def localSide (R : Interface J A) (c : Instance J) (t : Tree A) :
    Side (Letter J) (Letters c) :=
  ⟨fun u a => (sample (R c) t u).2 (.inl a),fun i u z => (sample (R c) t u).2 (.inr (i,z))⟩

theorem wire_sensors [Fintype A] (J : Band) {ac : A → ℕ} (ha : Function.Injective ac)
    {P : Tree A → Prop} (h : Recognizes J P) :
    ∃ f, Wired f ac (fun (c : Instance J) i t => P (dive (watchAt J (data c,portsId c i)) t)) := by
  obtain ⟨d,w⟩ := constant RawTriple ha h
  refine ⟨sensor J d,fun c => ⟨slot_inj _ _,slots_eq _ _ _,fun i => ?_⟩⟩
  apply path_exact
  obtain ⟨S,B,q,s,m,e⟩ := w (data c)
  exact ⟨S,B,q,s,⟨m.injective,m.mem,m.init,m.delta⟩,e⟩

noncomputable def hidden (J : Band) : Interface J (Letter J) :=
  fun c => listedMarker (channels c) J

theorem hidden_wired (J : Band) :
    ∃ f, Wired f (letterId (boards J)) (hidden J) := by
  obtain ⟨f,h⟩ := wire_sensors J (letter_inj (boards J)) (game_test J)
  refine ⟨f,fun c => ⟨(h c).inj,(h c).list,fun i => ((h c).ready i).congr ?_⟩⟩
  intro t
  dsimp only [watchAt]
  rw [(h c).list,path_probe (h c).inj _ _ ((channels c).all i)]
  rfl

def dupN (l : RawTriple → List ℕ) (j : ℕ → ℕ) (z : RawTriple × List ℕ) :=
  (l z.1).any fun a => (l z.1).any fun b =>
    z.2.contains (j a) && z.2.contains (j b) && !(decide (a = b))

theorem dup_rec {l : RawTriple → List ℕ} {j : ℕ → ℕ} (h : Primrec l) (k : Primrec j) :
    Primrec (dupN l j) := by
  change Primrec (fun z => dupN l j z)
  unfold dupN
  refine anyP (h.comp .fst) (anyP (h.comp (fstP .fst))
    (andP (andP (hasP (by program) (k.comp (by program))) (hasP (by program) (k.comp .snd)))
      (by program)))

theorem dup_exact {l : RawTriple → List ℕ} {j : ℕ → ℕ} {x : RawTriple} {D : Type}
    {dl : Listing D} {dc : D → ℕ} {ic : H → ℕ} (il : Listing H) (idx : D → H)
    (hi : Function.Injective ic) (hd : Function.Injective dc) (li : l x = dl.states.map dc)
    (e : ∀ z, j (dc z) = ic (idx z)) (v : H → Prop) :
    dupN l j (x,bitsN il ic v) = true ↔ ∃ a b, v (idx a) ∧ v (idx b) ∧ a ≠ b := by
  simp only [dupN,li,List.any_map,Function.comp_def,List.any_eq_true,dl.all,true_and,
    Bool.and_eq_true,e,bit_at hi,hd.eq_iff,Bool.not_eq_true',decide_eq_false_iff_not,and_assoc]

def unequalN (al : Listing A) (i : Bool) (z : RawTriple × List ℕ) :=
  (alphabet al).any fun a => (records al z.1).any fun b =>
    z.2.contains (ax a) && z.2.contains (ix i b) && !(decide (a = (unpackN b : File).1))

theorem ax_rec : Primrec ax := codeP ((Primrec.const _).pair .id)

theorem ix_rec (i : Bool) : Primrec (ix i) := codeP ((Primrec.const _).pair .id)

theorem unequal_rec (al : Listing A) (i : Bool) : Primrec (unequalN al i) :=
  anyP (.const _) (anyP ((records_rec al).comp (fstP .fst))
    (andP (andP (hasP (sndP (fstP .fst)) (ax_rec.comp (sndP .fst)))
      (hasP (sndP (fstP .fst)) ((ix_rec i).comp .snd)))
      (notP (eqP (sndP .fst) (fstP (unpackP (X := File) .snd))))))

theorem ix_eq (al : Listing A) {v : Twins A} (i : Bool) (z : Record al v) :
    ix i (recordId al z) = slotId al (Sum.inr (i,z)) := by cases i <;> rfl

theorem unequal_exact (c : Instance J) (i : Bool) (v : Channel c → Prop) :
    unequalN (boards J) i (data c,bitsN (channels c) (portsId c) v) = true ↔
      ∃ a b, v (.inl a) ∧ v (.inr (i,b)) ∧ a ≠ b.1 := by
  have e (a : Letter J) : ax (letterId (boards J) a) = portsId c (.inl a) := rfl
  have g (z : Letters c) : (unpackN (recordId (boards J) z) : File).1 = letterId (boards J) z.1 :=
    by simp [recordId]
  simp only [unequalN,data,records_eq,alphabet,List.any_map,Function.comp_def,List.any_eq_true,
    (boards J).all,(evidenceList _ _).all,true_and,Bool.and_eq_true,e,ix_eq,
    bit_at (slot_inj (boards J) c.v),g,(letter_inj (boards J)).eq_iff,
    Bool.not_eq_true',decide_eq_false_iff_not,and_assoc]
end Uniform
end Effective
end Index
