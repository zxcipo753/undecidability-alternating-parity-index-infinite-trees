module
public import Index.DeviceFamilies
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable {d : Device X} {x : X} {ac : A → ℕ} {L : Tree A → Prop}

def pathD (d : Device X) (n : X → ℕ) (hn : Primrec n) : Device X where
  states x := (List.range (n x+1)).map (fun j => code (true,j)) ++
    (d.states x).map (fun q => code (false,q))
  start x := code (true,n x)
  step x q a p :=
    let z : Bool × ℕ := unpackN q
    bif z.1 then bif decide (z.2 = 0) then p (false,code (false,d.start x),0)
      else p (true,code (true,z.2-1),0)
    else d.step x z.2 a (fun k => p (k.1,code (false,k.2.1),k.2.2))
  enum := appendP (mapP (rangeP (addP hn (.const 1))) (by routine))
    (mapP d.enum (by routine))
  init := codeP ((Primrec.const _).pair hn)
  computeStep := by
    intro Y _ x r a p hx hr ha hp
    have z : Primrec (fun y => (unpackN (r y) : Bool × ℕ)) := unpackP hr
    refine (fstP z).cond ((eqP (sndP z) (.const 0)).cond (hp.comp .id ?_) (hp.comp .id ?_))
      (d.computeStep hx (sndP z) ha ?_)
    · exact (Primrec.const _).pair ((codeP ((Primrec.const _).pair (d.init.comp hx))).pair (.const _))
    · exact (Primrec.const _).pair
        ((codeP ((Primrec.const _).pair (subP (sndP z) (.const _)))).pair (.const _))
    · unfold Primrec₂
      apply hp.comp .fst
      routine

def dive (n : ℕ) (t : Tree A) := subtree t (false :: List.replicate n true)

theorem next_ok (B : Test J A Q) (q : Q) (b : Bool) (v : ∀ t, Accept B q t ↔ L t)
    (t : Tree A) : Accept (nextTest B q b) none t ↔ L (subtree t [b]) := by
  unfold Accept
  rw [one_step (run_bound _ _)]
  change Win (run (nextTest B q b) t) true ([b],some q) ↔ _
  rw [subtree_exact,← v]
  exact embed (run_bound B _) (fun z => (z.1,some z.2))
    (by rintro ⟨u,r⟩ ⟨w,s⟩; simp) (fun _ _ => Iff.rfl) ([],q)

theorem path_exact {n : X → ℕ} {hn : Primrec n} (h : Computes d x ac J L) :
    Computes (pathD d n hn) x ac J (fun t => L (dive (n x) t)) := by
  obtain ⟨S,B,q,e,m,v⟩ := h
  let f := pathD d n hn
  suffices ∀ k ≤ n x, ∃ (T : Type) (C : Test J A T) (r : T) (s : T → ℕ),
      Function.Injective s ∧ s r = code (true,k) ∧ (∀ t, Accept C r t ↔ L (dive k t)) ∧
      (∀ y, s y ∈ f.states x ∧ ∀ j > k, s y ≠ code (true,j)) ∧
      ∀ y a p, f.step x (s y) (ac a) p = true ↔ C.delta y a (fun z => p (exitKey s z) = true) by
    obtain ⟨T,C,r,s,i,b,l,u,g⟩ := this _ le_rfl
    exact ⟨T,C,r,s,⟨i,fun y => (u y).1,b.symm,g⟩,l⟩
  intro k
  induction k with
  | zero =>
    intro hk
    let s : Option S → ℕ := fun z => match z with
      | none => code (true,0)
      | some y => code (false,e y)
    refine ⟨_,nextTest B q false,none,s,?_,rfl,next_ok B q false v,?_,?_⟩
    · rintro (_|y) (_|z) <;> simp [s,code_inj.eq_iff,m.injective.eq_iff]
    · rintro (_|y)
      · exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩),
          fun j a b => (Nat.ne_of_lt a) (Prod.mk.inj (code_inj b)).2⟩
      · exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,m.mem y,rfl⟩),by simp [s,code_inj.eq_iff]⟩
    · rintro (_|y) a p
      · simp [s,f,pathD,nextTest,exitKey,base,m.init]
      · simp only [f,pathD,s,unpack_code,Bool.cond_false]
        exact m.delta y a _
  | succ k ih =>
    intro hk
    obtain ⟨T,C,r,s,i,b,l,u,g⟩ := ih (by omega)
    let w : Option T → ℕ := fun z => match z with
      | none => code (true,k+1)
      | some y => s y
    refine ⟨_,nextTest C r true,none,w,?_,rfl,?_,?_,?_⟩
    · rintro (_|y) (_|z)
      · exact fun _ => rfl
      · exact fun h => False.elim ((u z).2 _ (Nat.lt_succ_self k) h.symm)
      · exact fun h => False.elim ((u y).2 _ (Nat.lt_succ_self k) h)
      · exact fun h => congrArg some (i h)
    · intro t
      rw [next_ok C r true l]
      simp [dive,descend_twice,List.replicate_succ']
    · rintro (_|y)
      · exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨k+1,List.mem_range.mpr (by omega),rfl⟩),
          fun j a h => (Nat.ne_of_lt a) (Prod.mk.inj (code_inj h)).2⟩
      · exact ⟨(u y).1,fun j a => (u y).2 j (by omega)⟩
    · rintro (_|y) a p
      · simp [f,pathD,w,nextTest,exitKey,b,base]
      · exact g y a p

theorem path_probe {c : H → ℕ} (hi : Function.Injective c) (l : List H)
    (i : H) (h : i ∈ l) (t : Board J) :
    dive ((l.map c).idxOf (c i)) t = probe i l t := by
  induction l generalizing t with
  | nil => contradiction
  | cons j l ih =>
    by_cases a : i = j
    · subst j; simp [dive,probe]
    have ne : c j ≠ c i := fun v => a (hi v).symm
    rw [probe,ite_eq_right a,← ih ((List.mem_cons.mp h).resolve_left a)]
    simp [dive,ne,descend_twice,List.replicate_succ']

end Uniform
end Effective
end Index
