module
public import Index.CertificateTables
@[expose] public section
namespace Index
variable {A D I Q X : Type} {J : Band}

def fixedSome (il : Listing I) {K : I → Tree A → Prop} (x : ∀ i, FixedTable J (K i))
    (P : (I → Prop) → Prop) (m : ∀ p q : I → Prop, (∀ i, p i → q i) → P p → P q)
    (test : (I → Bool) → Bool) (ok : ∀ w, test w = true ↔ P (fun i => w i = true)) :
    FixedTable J (fun t => ∃ u, P (sample K t u).2) := by
  let B := somewhere J (fun z : Signals A I => P z.2)
  have inc : MonotoneInput B := fun _ _ _ _ _ h => Or.imp (m _ _ h) id
  let b : SignalTable B :=
    ⟨fun _ _ v w => test v || w (false,(),sink J false) || w (true,(),sink J false),
      by intro q a h w; simp [B,somewhere,ok,or_assoc]⟩
  exact fixedChange (fixedExpand il listUnit inc b () x) (fun _ => some_exact _ _ _)

def fixedEvery (il : Listing I) {K : I → Tree A → Prop} (x : ∀ i, FixedTable J (K i))
    (P : (I → Prop) → Prop) (m : ∀ p q : I → Prop, (∀ i, p i → q i) → P p → P q)
    (test : (I → Bool) → Bool) (ok : ∀ w, test w = true ↔ P (fun i => w i = true)) :
    FixedTable J (fun t => ∀ u, P (sample K t u).2) := by
  let B := everywhere J (fun z : Signals A I => P z.2)
  have inc : MonotoneInput B := fun _ _ _ _ _ h p => ⟨m _ _ h p.1,p.2⟩
  let b : SignalTable B :=
    ⟨fun _ _ v w => test v && w (false,(),sink J true) && w (true,(),sink J true),
      by intro q a h w; simp [B,everywhere,ok,and_assoc]⟩
  exact fixedChange (fixedExpand il listUnit inc b () x) (fun _ => all_exact _ _ _)

def bitList (al : Listing A) (dl : Listing D) : Listing (Bit A D) :=
  listSum al (listPair listBool dl)

noncomputable def listedMarker (l : Listing (Bit A D)) (J : Band) (i : Bit A D) (t : Board J) :=
  W (probe i l.states t)

def markerCode (l : Listing (Bit A D)) (J : Band) (i : Bit A D) :
    FixedTable J (listedMarker l J i) :=
  letI := l.eq
  fixedProbe J i l.states

noncomputable def listedSide (l : Listing (Bit A D)) (t : Board J) : Side A D :=
  let v := sample (listedMarker l J) t
  ⟨fun u a => (v u).2 (.inl a),fun i u d => (v u).2 (.inr (i,d))⟩

def clashCode (al : Listing A) (dl : Listing D) (J : Band) :
    FixedTable J (fun t : Board J => Clash (listedSide (bitList al dl) t)) := by
  letI := al.eq
  letI := dl.eq
  letI := enumerated al
  letI := enumerated dl
  let l := bitList al dl
  let P := fun s : Bit A D → Prop => (∃ a b, s (.inl a) ∧ s (.inl b) ∧ a ≠ b) ∨
      ∃ i a b, s (.inr (i,a)) ∧ s (.inr (i,b)) ∧ a ≠ b
  have mono : ∀ x y : Bit A D → Prop, (∀ i, x i → y i) → P x → P y := by
    rintro _ _ m (⟨a,b,r,s,n⟩|⟨i,a,b,r,s,n⟩)
    · exact Or.inl ⟨a,b,m _ r,m _ s,n⟩
    · exact Or.inr ⟨i,a,b,m _ r,m _ s,n⟩
  let test := fun s : Bit A D → Bool => decide
    ((∃ a b, s (.inl a) = true ∧ s (.inl b) = true ∧ a ≠ b) ∨
      ∃ i a b, s (.inr (i,a)) = true ∧ s (.inr (i,b)) = true ∧ a ≠ b)
  refine fixedChange (fixedSome l (markerCode l J) P mono test (fun _ => decide_eq_true_iff)) ?_
  intro t
  constructor
  · rintro ⟨u,h|⟨i,e⟩⟩
    · exact Or.inl ⟨u,h⟩
    · exact Or.inr ⟨i,u,e⟩
  · rintro (⟨u,e⟩|⟨i,u,e⟩)
    · exact ⟨u,Or.inl e⟩
    · exact ⟨u,Or.inr ⟨i,e⟩⟩

abbrev Shield (al : Listing A) (dl : Listing D) (J : Band) (P : Side A D → Prop) :=
  FixedTable J (fun t : Board J =>
    Clash (listedSide (bitList al dl) t) ∨ P (listedSide (bitList al dl) t))

variable {al : Listing A} {dl : Listing D} {P N : Side A D → Prop}

def shieldAnd (x : Shield al dl J P) (y : Shield al dl J N) :
    Shield al dl J (fun s => P s ∧ N s) :=
  fixedChange (fixedAnd x y) (fun _ => by tauto)

def trackCode (al : Listing A) (dl : Listing D) (xl : Listing X) (idx : X → Bit A D)
    (select : Side A D → Bits X)
    (view : ∀ (t : Board J) u a, select (listedSide (bitList al dl) t) u a ↔
      (sample (listedMarker (bitList al dl) J) t u).2 (idx a))
    (clean : ∀ s, ¬ Clash s → ¬ Collision (select s))
    {K : Tree X → Prop} (x : FixedTable J K) :
    Shield al dl J (fun s => ∃ y, Full (select s) y ∧ K y) := by
  letI := enumerated xl
  let l := bitList al dl
  let H := listedMarker l J
  let B := readTrack idx x.test (D := D) (A := A)
  have pos : MonotoneInput B := fun _ _ _ _ _ m ⟨a,l',e⟩ => ⟨a,m _ l',e⟩
  let tab : SignalTable B := ⟨fun q _ h w =>
    decide (∃ a, h (idx a) = true ∧ x.table.read q a w = true),
    by intro q a h w; simp only [decide_eq_true_eq,x.table.spec,B,readTrack]⟩
  let all := fixedEvery l (markerCode l J) (fun v => ∃ a, v (idx a))
    (fun _ _ m ⟨a,z⟩ => ⟨a,m _ z⟩) (fun w => decide (∃ a, w (idx a) = true))
    (fun _ => decide_eq_true_iff)
  let runIt := fixedExpand l x.states pos tab x.start (markerCode l J)
  refine fixedChange (fixedOr (clashCode al dl J) (fixedAnd all runIt)) ?_
  intro t
  by_cases c : Clash (listedSide l t)
  · exact iff_of_true (Or.inl c) (Or.inl c)
  have eq : ∀ y, Full (select (listedSide l t)) y →
      (Accept B x.start (sample H t) ↔ K y) := by
    intro y e
    rw [← x.spec]
    apply embed (run_bound x.test y) id Function.injective_id _ ([],x.start)
    intro z T
    constructor
    · exact fun p => ⟨y z.1,(view t _ _).mp (e z.1),p⟩
    · rintro ⟨a,h,p⟩
      have f := (unique_track (clean _ c) e z.1 a).mp ((view t _ _).mpr h)
      subst a
      exact p
  change (Clash (listedSide l t) ∨ _ ) ↔ (Clash (listedSide l t) ∨ _)
  rw [or_iff_right c,or_iff_right c]
  constructor
  · rintro ⟨r,p⟩
    choose y h using r
    have e : Full (select (listedSide l t)) y := fun u => (view t u _).mpr (h u)
    exact ⟨y,e,(eq y e).mp p⟩
  · rintro ⟨y,e,p⟩
    exact ⟨fun u => ⟨_,(view t u _).mp (e u)⟩,(eq y e).mpr p⟩

end Index
