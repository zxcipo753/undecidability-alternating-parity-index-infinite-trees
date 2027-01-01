module
public import Index.DeviceOps
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

def headN (r : ℕ) := code (0,r)
def midN (b : Bool) (r : ℕ) := code (1,code (b,r))
def sideN (i r : ℕ) := code (2,code (i,r))

noncomputable def mix (ac : A → ℕ) (ic : H → ℕ) (il : Listing H) (v : Signals A H) :=
  code (ac v.1,(il.states.filter (fun i => decide (v.2 i))).map ic)

def valuesN (a : ℕ) := (unpackN a : ℕ × List ℕ).2
def labelN (a : ℕ) := (unpackN a : ℕ × List ℕ).1

theorem value_mix (ac : A → ℕ) {ic : H → ℕ} (inj : Function.Injective ic)
    (il : Listing H) (a : Signals A H) (i : H) :
    (valuesN (mix ac ic il a)).contains (ic i) = true ↔ a.2 i := by
  simp [valuesN,mix,inj.eq_iff,il.all]

theorem mix_inj {ac : A → ℕ} {ic : H → ℕ} (ha : Function.Injective ac)
    (hi : Function.Injective ic) (il : Listing H) : Function.Injective (mix ac ic il) := by
  intro a b h
  apply Prod.ext
  · exact ha (Prod.mk.inj (code_inj h)).1
  · funext i
    apply propext
    rw [← value_mix ac hi il a i,h,value_mix ac hi]

def wiring (l : X → List ℕ) (d : Device X) (f : Device (X × ℕ))
    (x : X) (r a : ℕ) (p : Answers) :=
  let z : ℕ × ℕ := unpackN r
  let v : Bool × ℕ := unpackN z.2
  let w : ℕ × ℕ := unpackN z.2
  bif decide (z.1 = 0) then
    d.step x z.2 (code (a,(l x).filter (fun i => p (true,sideN i (f.start (x,i)),0))))
      (fun k => p (false,midN k.1 k.2.1,k.2.2))
  else bif decide (z.1 = 1) then p (v.1,headN v.2,0)
  else f.step (x,w.1) w.2 a (fun k => p (k.1,sideN w.1 k.2.1,k.2.2))

def wire (l : X → List ℕ) (hl : Primrec l) (d : Device X) (f : Device (X × ℕ)) : Device X where
  states x := (d.states x).map headN ++ ((cross [false,true] (d.states x)).map
    (fun z => midN z.1 z.2) ++ (l x).flatMap (fun i => (f.states (x,i)).map (sideN i)))
  start x := headN (d.start x)
  step := wiring l d f
  enum := by
    refine appendP (mapP d.enum ?_) (appendP (mapP (crossP (.const _) d.enum) ?_)
      (flatP hl (mapP f.enum ?_))) <;> simp only [headN,midN,sideN] <;> routine
  init := codeP ((Primrec.const 0).pair d.init)
  computeStep := by
    intro Y _ x r a p hx hr ha hp
    have z : Primrec (fun y => (unpackN (r y) : ℕ × ℕ)) := unpackP hr
    have v : Primrec (fun y => (unpackN (unpackN (r y) : ℕ × ℕ).2 : Bool × ℕ)) := unpackP (sndP z)
    have w : Primrec (fun y => (unpackN (unpackN (r y) : ℕ × ℕ).2 : ℕ × ℕ)) := unpackP (sndP z)
    unfold wiring
    dsimp only
    refine (eqP (fstP z) (.const _)).cond (d.computeStep hx (sndP z)
      (codeP (ha.pair (filterP (hl.comp hx) ?_))) ?_)
      ((eqP (fstP z) (.const _)).cond
        (hp.comp .id ((fstP v).pair ((codeP ((Primrec.const 0).pair (sndP v))).pair (.const 0))))
        (f.computeStep (hx.pair (fstP w)) (sndP w) ha ?_))
    · apply hp.comp .fst
      unfold sideN
      exact Primrec.pair (.const _) ((codeP ((Primrec.const 2).pair (codeP (Primrec.snd.pair
        (f.init.comp ((hx.comp .fst).pair .snd)))))).pair (.const 0))
    · unfold Primrec₂
      apply hp.comp .fst
      unfold midN
      routine
    · unfold Primrec₂
      apply hp.comp .fst
      unfold sideN
      exact Primrec.pair (fstP .snd)
        ((codeP ((Primrec.const 2).pair (codeP (((fstP w).comp .fst).pair (fstP (sndP .snd)))))).pair
          (sndP (sndP .snd)))

def wireId {S : H → Type} (ic : H → ℕ) (e : Q → ℕ) (u : ∀ i, S i → ℕ) :
    Expanded Q S → ℕ
  | .inl q => headN (e q)
  | .inr (.inl z) => midN z.1 (e z.2)
  | .inr (.inr v) => sideN (ic v.1) (u v.1 v.2)

theorem wire_exact {l : X → List ℕ} {hl : Primrec l} {d : Device X} {f : Device (X × ℕ)}
    {ac : A → ℕ} {ic : H → ℕ} {il : Listing H} {x : X}
    {B : Test J (Signals A H) Q} {q : Q} {e : Q → ℕ} {R : H → Tree A → Prop}
    (hi : Function.Injective ic) (li : l x = il.states.map ic)
    (m : MonotoneInput B) (b : Implements d x (mix ac ic il) B q e)
    (h : ∀ i, Computes f (x,ic i) ac J (R i)) :
    Computes (wire l hl d f) x ac J (fun t => Accept B q (sample R t)) := by
  unfold Computes at h
  choose S C z u cert ok using h
  refine ⟨_,expand B C z,.inl q,wireId ic e u,⟨?_,?_,congrArg headN b.init,?_⟩,fun t =>
    ⟨fun a => (determined (run_bound B (sample R t)) ([],q)).resolve_right
      (expand_excludes (b := true) m ok a),fun a =>
      (determined (run_bound (expand B C z) t) ([],.inl q)).resolve_right
        (fun p => expand_excludes (b := false) m ok p a)⟩⟩
  · rintro (r|⟨g,r⟩|⟨i,r⟩) (s|⟨k,s⟩|⟨j,s⟩) <;>
      simp [wireId,headN,midN,sideN,code_inj.eq_iff,b.injective.eq_iff,hi.eq_iff]
    rintro rfl h
    exact ⟨rfl,heq_of_eq ((cert i).injective h)⟩
  · rintro (r|⟨g,r⟩|⟨i,r⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,b.mem r,rfl⟩)
    · exact List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨(g,e r),(mem_cross _ _ _).mpr ⟨by cases g <;> simp,b.mem r⟩,rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨ic i,by rw [li]; exact List.mem_map.mpr ⟨_,il.all i,rfl⟩,
          List.mem_map.mpr ⟨_,(cert i).mem r,rfl⟩⟩))
  · rintro (r|⟨g,r⟩|⟨i,r⟩) a p
    · let V : H → Prop := fun i => p (true,sideN (ic i) (u i (z i)),0) = true
      have eq : code (ac a,(l x).filter (fun j => p (true,sideN j (f.start (x,j)),0))) =
          mix ac ic il (a,V) := by
        rw [li,List.filter_map]
        simp [mix,V,Function.comp_def,(cert _).init]
      simp only [wire,wireId,wiring,headN,unpack_code,decide_true,Bool.cond_true,eq,b.delta]
      exact ⟨fun v => ⟨V,fun _ => id,v⟩,fun ⟨y,j,v⟩ => m _ _ y V _ j v⟩
    · simp [wire,wireId,wiring,midN,expand,exitKey,headN,base]
    · simp only [wire,wireId,wiring,sideN,unpack_code,show decide ((2:ℕ) = 0) = false by decide,
        show decide ((2:ℕ) = 1) = false by decide,Bool.cond_false]
      exact (cert i).delta r a _

end Uniform
end Effective
end Index
