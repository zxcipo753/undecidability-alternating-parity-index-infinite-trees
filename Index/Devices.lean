module
public import Index.BandSynthesis
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

def code {T : Type} [Primcodable T] (v : T) := Encodable.encode v
def unpackN {T : Type} [Primcodable T] [Inhabited T] (n : ℕ) : T :=
  (Encodable.decode n).getD default

@[simp]
theorem unpack_code [Inhabited X] (x : X) : unpackN (code x) = x := by
  simp [unpackN,code]

theorem code_inj : Function.Injective (@code X _) := Encodable.encode_injective

theorem codeP {f : Y → X} (h : Primrec f) : Primrec (fun y => code (f y)) :=
  Primrec.encode.comp h

theorem unpackP [Inhabited X] {f : Y → ℕ} (h : Primrec f) :
    Primrec (fun y => (unpackN (f y) : X)) := fallbackP (decodeP h) (.const _)

macro "routine" : tactic => `(tactic| repeat' first | program_step | apply codeP | apply unpackP)

abbrev Answers := Key → Bool

structure Device (X : Type) [Primcodable X] where
  states : X → List ℕ
  start : X → ℕ
  step : X → ℕ → ℕ → Answers → Bool
  enum : Primrec states
  init : Primrec start
  computeStep : ∀ {Y : Type} [Primcodable Y] {x : Y → X} {q a : Y → ℕ} {p : Y → Answers},
    Primrec x → Primrec q → Primrec a → Primrec₂ p →
    Primrec (fun y => step (x y) (q y) (a y) (p y))

def exitKey (e : Q → ℕ) (z : Atom J Q) : Key := (z.1,e z.2.1,z.2.2.val)

structure Implements (d : Device X) (x : X) (ac : A → ℕ) (B : Test J A Q) (q : Q)
    (e : Q → ℕ) : Prop where
  injective : Function.Injective e
  mem : ∀ r, e r ∈ d.states x
  init : d.start x = e q
  delta : ∀ r a p, d.step x (e r) (ac a) p = true ↔ B.delta r a (fun z => p (exitKey e z) = true)

def Computes (d : Device X) (x : X) (ac : A → ℕ) (J : Band) (L : Tree A → Prop) :=
  ∃ (Q : Type) (B : Test J A Q) (q : Q) (e : Q → ℕ), Implements d x ac B q e ∧ ∀ t, Accept B q t ↔ L t

theorem Computes.congr {d : Device X} {x : X} {ac : A → ℕ} {L N : Tree A → Prop}
    (h : Computes d x ac J L) (eq : ∀ t, L t ↔ N t) : Computes d x ac J N :=
  (funext fun t => propext (eq t) : L = N) ▸ h

def indexKey (l : List ℕ) (z : Key) : Key := (z.1,l.idxOf z.2.1,z.2.2)

def renderBit (d : Device X) (x : X) (c : Column) :=
  d.step x ((d.states x)[c.1]?.getD 0) c.2.1 (fun z => c.2.2.contains (indexKey (d.states x) z))

def serialize (al : Listing A) (J : Band) (d : Device X) (x : X) :=
  let l := d.states x
  code ((J.lo,J.width,l.length,l.idxOf (d.start x),
    (columnsOf (alphabet al) J.width l.length).map (renderBit d x)) : TapeCode)

theorem serialize_rec (al : Listing A) (J : Band) (d : Device X) : Primrec (serialize al J d) := by
  change Primrec (fun x => serialize al J d x)
  unfold serialize
  dsimp only
  apply codeP
  refine Primrec.pair (.const _) (Primrec.pair (.const _) (Primrec.pair (sizeP d.enum)
    (Primrec.pair (idxP d.enum d.init) (mapP ((columns_rec _).comp (.const _) (sizeP d.enum)) ?_))))
  unfold renderBit
  refine d.computeStep .fst (fallbackP (getP (d.enum.comp .fst) (fstP .snd)) (.const _))
    (fstP (sndP .snd)) ?_
  unfold Primrec₂ indexKey
  program
  exact d.enum.comp (by program)

theorem serialized (al : Listing A) {d : Device X} {x : X} {L : Tree A → Prop}
    (h : Computes d x (letterId al) J L) :
    (∃ t, readNumber al (serialize al J d x) = some t ∧ t.band = J) ∧
    meaningOf al (serialize al J d x) = L := by
  obtain ⟨S,B,q,e,m,ok⟩ := h
  let l := d.states x
  let i : S → Fin l.length := fun r => ⟨l.idxOf (e r),List.idxOf_lt_length_of_mem (m.mem r)⟩
  have get : ∀ r, l[(i r).val] = e r := fun r => List.getElem_idxOf (i r).isLt
  have inj : Function.Injective i := by
    intro r s eq
    apply m.injective
    rw [← get r,← get s,eq]
  let bits : Matrix J A l.length := fun c => renderBit d x (column al c)
  let t : FiniteTest A := ⟨J,l.length,i q,bits⟩
  have eq : serialize al J d x = Encodable.encode (save al t) := by
    unfold serialize
    dsimp only
    rw [m.init,← columns_eq,List.map_map]
    rfl
  have read : readNumber al (serialize al J d x) = some t := by
    rw [eq,readNumber,Encodable.encodek,Option.bind_some,restore_save]
  refine ⟨⟨t,read,rfl⟩,?_⟩
  funext y
  simp [meaningOf,read]
  refine Iff.trans ?_ (ok y)
  have bit (r : S) (a : A) (v : Atom J (Fin l.length) → Bool) :
      bits (i r,a,v) = true ↔ B.delta r a (fun z => v (z.1,i z.2.1,z.2.2) = true) := by
    change d.step x (l[(i r).val]?.getD 0) (letterId al a) _ = true ↔ _
    rw [List.getElem?_eq_getElem (i r).isLt,get,Option.getD_some,m.delta]
    apply iff_of_eq
    apply congrArg (B.delta r a)
    funext z
    apply propext
    change (support v).contains (key (z.1,i z.2.1,z.2.2)) = true ↔ _
    rw [List.contains_iff_mem,support_iff]
    simp only [key_inj.eq_iff,exists_eq_right]
  refine embed (run_bound B y) (H := run (matrixTest (same al) bits) y)
    (fun z => (z.1,i z.2)) (by rintro ⟨u,r⟩ ⟨v,s⟩; simp [inj.eq_iff]) ?_ ([],q)
  rintro ⟨u,r⟩ P
  constructor
  · intro h
    refine ⟨y u,fun z => decide (exits J u P z),(same_iff _ _ _).mpr rfl,
      (bit _ _ _).mpr ?_,fun _ k => of_decide_eq_true k⟩
    exact B.mono _ _ _ _ (fun _ k => decide_eq_true k) h
  · rintro ⟨a,v,c,f,g⟩
    obtain rfl := (same_iff _ _ _).mp c
    exact B.mono _ _ _ _ (fun _ => g _) ((bit _ _ _).mp f)

end Uniform
end Effective
end Index
