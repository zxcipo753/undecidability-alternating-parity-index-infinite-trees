module
public import Index.Devices
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable {d f : Device X} {x : X} {ac : A → ℕ} {L N : Tree A → Prop}

theorem fixed_step [Fintype Q] [Fintype A] (B : Test J A Q)
    (a : A → ℕ) (s : Q → ℕ) {r b : Y → ℕ} {p : Y → Answers}
    (hr : Primrec r) (hb : Primrec b) (hp : Primrec₂ p) :
    PrimrecPred (fun y => ∃ q z, s q = r y ∧ a z = b y ∧
      B.delta q z (fun w => p y (exitKey s w) = true)) := by
  apply fin_ex
  intro i
  apply fin_ex
  intro z
  refine PrimrecPred.and (Primrec.eq.comp (.const _) hr)
    (PrimrecPred.and (Primrec.eq.comp (.const _) hb) ?_)
  have k (v : Atom J Q → Bool) : PrimrecPred (fun y =>
      B.delta i z (fun w => v w = true) ∧ ∀ w, p y (exitKey s w) = v w) :=
    PrimrecPred.and (Primrec.primrecPred (.const _))
      (fin_all fun w => Primrec.eq.comp (hp.comp .id (.const _)) (.const _))
  apply (fin_ex k).of_eq
  intro y
  exact ⟨fun ⟨_,h,e⟩ => B.mono _ _ _ _ (fun w l => (e w).trans l) h,fun t => ⟨_,t,fun _ => rfl⟩⟩

theorem constant [Fintype A] (X : Type) [Primcodable X] (ha : Function.Injective ac)
    (h : Recognizes J L) : ∃ d : Device X, ∀ x, Computes d x ac J L := by
  obtain ⟨S,u,B,q,e⟩ := h
  let l : Listing S := ⟨Finset.univ.toList,by simp,inferInstance⟩
  let s := letterId l
  let d : Device X := ⟨fun _ => l.states.map s,fun _ => s q,fun _ r b p =>
    decide (∃ i a, s i = r ∧ ac a = b ∧ B.delta i a (fun w => p (exitKey s w) = true)),
    .const _,.const _,fun _ hr hb hp => (fixed_step B ac s hr hb hp).decide⟩
  refine ⟨d,fun x => ⟨S,B,q,s,⟨letter_inj l,fun i => List.mem_map.mpr ⟨i,l.all _,rfl⟩,
    rfl,?_⟩,e⟩⟩
  intro i a p
  simp only [d,decide_eq_true_eq,s,(letter_inj l).eq_iff,ha.eq_iff,exists_eq_left,exists_and_left]

def pairStep (d f : Device X) (b : Bool) (x : X) (q a : ℕ) (p : Answers) :=
  let u : Bool × ℕ := unpackN (q-1)
  let left := fun n => d.step x n a (fun w => p (w.1,code (false,w.2.1)+1,w.2.2))
  let right := fun n => f.step x n a (fun w => p (w.1,code (true,w.2.1)+1,w.2.2))
  bif decide (q = 0) then
    bif b then left (d.start x) || right (f.start x) else left (d.start x) && right (f.start x)
  else bif u.1 then right u.2 else left u.2

def pairD (d f : Device X) (b : Bool) : Device X where
  states x := 0 :: ((d.states x).map (fun r => code (false,r)+1) ++
    (f.states x).map (fun r => code (true,r)+1))
  start _ := 0
  step := pairStep d f b
  enum := by
    apply consP (.const _)
    exact appendP (mapP d.enum (by routine)) (mapP f.enum (by routine))
  init := .const _
  computeStep := by
    intro Y _ x q a p hx hq ha hp
    have u : Primrec (fun y => (unpackN (q y-1) : Bool × ℕ)) :=
      unpackP (subP hq (.const _))
    have l {s : Y → ℕ} (k : Primrec s) := d.computeStep hx k ha (p := fun y w =>
      p y (w.1,code (false,w.2.1)+1,w.2.2)) (by unfold Primrec₂; apply hp.comp .fst; routine)
    have r {s : Y → ℕ} (k : Primrec s) := f.computeStep hx k ha (p := fun y w =>
      p y (w.1,code (true,w.2.1)+1,w.2.2)) (by unfold Primrec₂; apply hp.comp .fst; routine)
    exact (eqP hq (.const 0)).cond ((Primrec.const b).cond
      (orP (l (d.init.comp hx)) (r (f.init.comp hx)))
      (andP (l (d.init.comp hx)) (r (f.init.comp hx))))
      ((fstP u).cond (r (sndP u)) (l (sndP u)))

theorem pair_compute (h : Computes d x ac J L) (k : Computes f x ac J N) (b : Bool) :
    Computes (pairD d f b) x ac J (fun t => chooseAt b (fun i => if i then N t else L t)) := by
  obtain ⟨S,B,q,e,m,v⟩ := h
  obtain ⟨T,C,r,g,n,w⟩ := k
  let R : Bool → Type := fun i => by cases i; exact S; exact T
  let D : ∀ i, Test J A (R i) := fun i => by cases i; exact B; exact C
  let z : ∀ i, R i := fun i => by cases i; exact q; exact r
  let E : ∀ i, R i → ℕ := fun i => by cases i; exact e; exact g
  let s : SumQ R → ℕ := fun a => match a with
    | none => 0
    | some y => code (y.1,E y.1 y.2)+1
  refine ⟨_,combine D (rootPair b z),none,s,⟨?_,?_,rfl,?_⟩,?_⟩
  · rintro (_|⟨(_|_),i⟩) (_|⟨(_|_),j⟩) <;>
      simp [s,E,code_inj.eq_iff,m.injective.eq_iff,n.injective.eq_iff]
  · rintro (_|⟨(_|_),i⟩)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,m.mem i,rfl⟩))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,n.mem i,rfl⟩))
  · rintro (_|⟨(_|_),i⟩) a p
    · cases b <;> simp only [pairD,pairStep,s,decide_true,Bool.cond_true,Bool.cond_false,
        m.init,n.init,Bool.or_eq_true,Bool.and_eq_true,m.delta,n.delta,combine,rootPair,
        chooseAt,Bool.exists_bool,Bool.forall_bool,Bool.false_eq_true,ite_true,ite_false] <;> rfl
    · simp only [pairD,pairStep,s,Nat.add_sub_cancel,unpack_code,Nat.succ_ne_zero,
        decide_false,Bool.cond_false,E]
      exact m.delta i a _
    · simp only [pairD,pairStep,s,Nat.add_sub_cancel,unpack_code,Nat.succ_ne_zero,
        decide_false,Bool.cond_false,Bool.cond_true,E]
      exact n.delta i a _
  · intro t
    rw [combine_exact]
    cases b <;> simp [rootPair,chooseAt,D,z,v,w]

theorem Computes.meet (h : Computes d x ac J L) (k : Computes f x ac J N) :
    Computes (pairD d f false) x ac J (fun t => L t ∧ N t) :=
  (pair_compute h k false).congr (by intro t; simp [chooseAt])

theorem Computes.join (h : Computes d x ac J L) (k : Computes f x ac J N) :
    Computes (pairD d f true) x ac J (fun t => L t ∨ N t) :=
  (pair_compute h k true).congr (by intro t; simp [chooseAt])

end Uniform
end Effective
end Index
