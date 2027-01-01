module
public import Index.TraceCompile
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable {x : X} {l : X → List ℕ} {ic : H → ℕ} {ac : A → ℕ} {il : Listing H}
  {f : Device (X × ℕ)} {R : H → Tree A → Prop}

structure Ports (x : X) (l : X → List ℕ) (ic : H → ℕ) (il : Listing H)
    (f : Device (X × ℕ)) (ac : A → ℕ) (J : Band) (R : H → Tree A → Prop) : Prop where
  inj : Function.Injective ic
  list : l x = il.states.map ic
  ready : ∀ i, Computes f (x,ic i) ac J (R i)

def scanD (J : Band) (b : Bool) (r : X × List ℕ → Bool) (hr : Primrec r) : Device X where
  states _ := [0]
  start _ := 0
  step x _ a p := bif b then r (x,valuesN a) && (p (false,0,(sink J true).val) &&
    p (true,0,(sink J true).val)) else r (x,valuesN a) ||
      (p (false,0,(sink J false).val) || p (true,0,(sink J false).val))
  enum := .const _
  init := .const _
  computeStep := by
    intro Y _ x _ a p hx _ ha hp
    have k := hr.comp (hx.pair (sndP (unpackP (X := ℕ × List ℕ) ha)))
    exact (Primrec.const b).cond (andP k (andP (hp.comp .id (.const _)) (hp.comp .id (.const _))))
      (orP k (orP (hp.comp .id (.const _)) (hp.comp .id (.const _))))

variable {hl : Primrec l} {r : X × List ℕ → Bool} {hr : Primrec r} {P : (H → Prop) → Prop}

noncomputable def bitsN (il : Listing H) (ic : H → ℕ) (v : H → Prop) :=
  (il.states.filter (fun i => decide (v i))).map ic

theorem bit_at (hi : Function.Injective ic) (il : Listing H) (v : H → Prop) (i : H) :
    (bitsN il ic v).contains (ic i) = true ↔ v i := by
  simp [bitsN,hi.eq_iff,il.all]

theorem scan_some (a : Ports x l ic il f ac J R)
    (m : ∀ v w : H → Prop, (∀ i, v i → w i) → P v → P w)
    (t : ∀ v, r (x,bitsN il ic v) = true ↔ P v) :
    Computes (wire l hl (scanD J false r hr) f) x ac J
      (fun y => ∃ u, P (sample R y u).2) := by
  let B := somewhere J (fun z : Signals A H => P z.2)
  have mono : MonotoneInput B := fun _ _ _ _ _ h => Or.imp (m _ _ h) id
  have ok : Implements (scanD J false r hr) x (mix ac ic il) B () (fun _ => 0) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => List.mem_cons_self,rfl,?_⟩
    intro _ z p
    simp only [scanD,valuesN,mix,unpack_code,Bool.cond_false,Bool.or_eq_true,
      B,somewhere,exitKey,Bool.exists_bool]
    exact or_congr (t z.2) Iff.rfl
  exact (wire_exact (hl := hl) a.inj a.list mono ok a.ready).congr (fun _ => some_exact _ _ _)

theorem scan_every (a : Ports x l ic il f ac J R)
    (m : ∀ v w : H → Prop, (∀ i, v i → w i) → P v → P w)
    (t : ∀ v, r (x,bitsN il ic v) = true ↔ P v) :
    Computes (wire l hl (scanD J true r hr) f) x ac J
      (fun y => ∀ u, P (sample R y u).2) := by
  let B := everywhere J (fun z : Signals A H => P z.2)
  have mono : MonotoneInput B := fun _ _ _ _ _ h k => ⟨m _ _ h k.1,k.2⟩
  have ok : Implements (scanD J true r hr) x (mix ac ic il) B () (fun _ => 0) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => List.mem_cons_self,rfl,?_⟩
    intro _ z p
    simp only [scanD,valuesN,mix,unpack_code,Bool.cond_true,Bool.and_eq_true,
      B,everywhere,exitKey,Bool.forall_bool]
    exact and_congr (t z.2) Iff.rfl
  exact (wire_exact (hl := hl) a.inj a.list mono ok a.ready).congr (fun _ => all_exact _ _ _)

def useD (d : Device X) (ls : X → List ℕ) (hs : Primrec ls) (j : ℕ → ℕ) (hj : Primrec j) :
    Device X where
  states := d.states
  start := d.start
  step x q a p := (ls x).any fun z => (valuesN a).contains (j z) && d.step x q z p
  enum := d.enum
  init := d.init
  computeStep := by
    intro Y _ x q a p hx hq ha hp
    exact anyP (hs.comp hx) (andP
      (hasP ((sndP (unpackP (X := ℕ × List ℕ) ha)).comp .fst) (hj.comp .snd))
      (d.computeStep (hx.comp .fst) (hq.comp .fst) .snd
        (p := fun z w => p z.1 w) (hp.comp (fstP .fst) .snd).to₂))

def existsBit (ls : X → List ℕ) (j : ℕ → ℕ) (z : X × List ℕ) :=
  (ls z.1).any (fun a => z.2.contains (j a))

theorem existsBit_rec {ls : X → List ℕ} {j : ℕ → ℕ} (hs : Primrec ls) (hj : Primrec j) :
    Primrec (existsBit ls j) :=
  anyP (hs.comp .fst) (hasP (sndP .fst) (hj.comp .snd))

def trackD (l : X → List ℕ) (hl : Primrec l) (f : Device (X × ℕ)) (J : Band)
    (d : Device X) (ls : X → List ℕ) (hs : Primrec ls) (j : ℕ → ℕ) (hj : Primrec j) :=
  pairD (wire l hl (scanD J true (existsBit ls j) (existsBit_rec hs hj)) f)
    (wire l hl (useD d ls hs j hj) f) false

theorem track_exact {D : Type} {d : Device X} {ls : X → List ℕ} {hs : Primrec ls}
    {j : ℕ → ℕ} {hj : Primrec j} {dc : D → ℕ} {dl : Listing D} {L : Tree D → Prop}
    (a : Ports x l ic il f ac J R) (idx : D → H)
    (enumerate : ls x = dl.states.map dc) (eq : ∀ z, j (dc z) = ic (idx z))
    (test : Computes d x dc J L) (y : Tree A → Prop)
    (safe : ∀ t, ¬ y t → ¬ Collision (fun u z => (sample R t u).2 (idx z)))
    {c : Device X} (yes : Computes c x ac J y) :
    Computes (pairD c (trackD l hl f J d ls hs j hj) true) x ac J
      (fun t => y t ∨ ∃ z, Full (fun u b => (sample R t u).2 (idx b)) z ∧ L z) := by
  obtain ⟨S,B,q,e,m,h⟩ := test
  let T : Test J (Signals A H) S :=
    ⟨fun q a P => ∃ b, a.2 (idx b) ∧ B.delta q b P,
      fun _ _ _ _ k => fun ⟨b,v,w⟩ => ⟨b,v,B.mono _ _ _ _ k w⟩⟩
  have pos : MonotoneInput T := fun _ _ _ _ _ k ⟨b,v,w⟩ => ⟨b,k _ v,w⟩
  have ready : Implements (useD d ls hs j hj) x (mix ac ic il) T q e := by
    refine ⟨m.injective,m.mem,m.init,?_⟩
    intro r z p
    simp only [useD,enumerate,List.any_map,Function.comp_def,List.any_eq_true,dl.all,
      true_and,Bool.and_eq_true,eq,value_mix _ a.inj,m.delta,T]
  have all := scan_every (hl := hl) (hr := existsBit_rec hs hj)
    (P := fun v => ∃ b, v (idx b)) a (fun _ _ inc ⟨b,t⟩ => ⟨b,inc _ t⟩)
    (by intro v; simp only [existsBit,enumerate,List.any_map,Function.comp_def,List.any_eq_true,dl.all,true_and,eq,bit_at a.inj])
  have runIt := wire_exact (hl := hl) a.inj a.list pos ready a.ready
  apply (yes.join (all.meet runIt)).congr
  intro t
  by_cases c : y t
  · exact iff_of_true (.inl c) (.inl c)
  let bits := fun u b => (sample R t u).2 (idx b)
  have sim (z) (w : Full bits z) : Accept T q (sample R t) ↔ L z := by
    rw [← h]
    apply embed (run_bound B z) id Function.injective_id _ ([],q)
    intro u P
    constructor
    · exact fun p => ⟨z u.1,w u.1,p⟩
    · rintro ⟨b,k,p⟩
      have u' := (unique_track (safe t c) w u.1 b).mp k
      subst b
      exact p
  rw [or_iff_right c,or_iff_right c]
  constructor
  · rintro ⟨v,k⟩
    choose z w using v
    exact ⟨z,w,(sim z w).mp k⟩
  · rintro ⟨z,w,k⟩
    exact ⟨fun u => ⟨_,w u⟩,(sim z w).mpr k⟩

end Uniform
end Effective
end Index
