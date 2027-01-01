module
public import Index.SignedReduction
@[expose] public section
namespace Index
namespace Effective

variable {Q G : Type}

def track (M : MachineRule Q G) (s : Config Q G) : ℕ → Option (Config Q G) :=
  Nat.rec (some s) (fun _ c => c.bind (stepConfig M))

def Stops (M : MachineRule Q G) (s : Config Q G) := ∃ k, track M s k = none

def Beginnings (s : Config Q G) (m : ℕ) (x : Text Q G) :=
  ∃ l a b, m ≤ l ∧ Room s l 0 a 0 b ∧ x = plain s l 0 a 0 b

theorem begins_valid (s : Config Q G) (m : ℕ) (x : Text Q G) (h : Beginnings s m x) :
    Vertex x := by
  obtain ⟨l,a,b,_,v,rfl⟩ := h
  exact .ordinary _ _ _ _ _ _ v

theorem timed_from (M : MachineRule Q G) (s : Config Q G) (zero : s.head = 0)
    (H : ℕ) (stop : track M s H = none) : Timed M H H s := by
  suffices ∀ n i, i+n = H → ∀ c, track M s i = some c → c.head ≤ i → Timed M H n c from
    this H 0 (Nat.zero_add _) _ rfl zero.le
  intro n
  induction n with
  | zero =>
    intro i e c h _
    rw [Nat.add_zero] at e
    rw [e,stop] at h
    contradiction
  | succ n ih =>
    intro i e c h b
    refine ⟨by omega, fun d k => ih (i+1) (by omega) d ?_ ?_⟩
    · change (track M s i).bind (stepConfig M) = _
      rw [h]
      exact k
    · have := step_space k
      omega

theorem loaded_witness (M : MachineRule Q G) (s : Config Q G) (zero : s.head = 0)
    (m n : ℕ) (no : ¬ Stops M s) : PrefixWitness Vertex (Beginnings s m) Errors (Edge M) n := by
  let c := fun i => (track M s i).getD s
  have e : ∀ i ≤ n, track M s i = some (c i) := by
    intro i _
    unfold c
    cases eq : track M s i with
    | none => exact False.elim (no ⟨i,eq⟩)
    | some => rfl
  have z : c 0 = s := rfl
  have step : ∀ i < n, stepConfig M (c i) = some (c (i+1)) := by
    intro i lt
    have h := e (i+1) lt
    change (track M s i).bind (stepConfig M) = _ at h
    rw [e i lt.le] at h
    exact h
  have head : ∀ i ≤ n, (c i).head ≤ i := by
    intro i
    induction i with
    | zero => exact fun _ => zero.le
    | succ i ih =>
      intro p
      have a := ih (by omega)
      have m := step i p
      unfold stepConfig at m
      cases t : M.rule (c i).control ((c i).tape (c i).head) with
      | none => rw [t] at m; contradiction
      | some x =>
        rw [t] at m
        rw [← Option.some.inj m]
        change moveHead (c i).head x.2.2 ≤ _
        rcases x.2.2 with _|(_|_) <;> simp [moveHead] <;> omega
  let l := n+1+m
  let x := fun i => plain (c i) l i (l-i) i (l-i)
  have room : ∀ i ≤ n, Room (c i) l i (l-i) i (l-i) := by
    intro i e
    have := head i e
    unfold Room l
    omega
  have valid : ∀ i ≤ n, Vertex (x i) :=
    fun i e => .ordinary _ _ _ _ _ _ (room i e)
  have reach : ∀ i ≤ n, Relation.ReflTransGen (Link Vertex (Edge M)) (x 0) (x i) := by
    intro i
    induction i with
    | zero => exact fun _ => .refl
    | succ i ih =>
      intro b
      refine .tail (ih (by omega)) ⟨valid _ (by omega),valid _ b,Or.inl ?_⟩
      unfold x
      rw [show l-i = l-(i+1)+1 by unfold l; omega]
      exact .run _ _ _ _ _ _ _ (step i b) (room _ (by omega)).1 (room _ b).1
  refine ⟨firstField (c n) l false,restField (l-n) n (l-n),digit true,x 0,?_,reach n le_rfl,?_⟩
  · exact ⟨l,l-0,l-0,by unfold l; omega,by rw [← z]; exact room 0 (by omega),by unfold x; rw [z]⟩
  · intro m hm
    have r : Room (c n) l m (l-n) n (l-n) := by
      have := head n le_rfl
      unfold Room l
      omega
    let t := fun p => testing (c n) l m (l-n) n (l-n) p p
    have v : ∀ p ≤ m, Vertex (t p) := fun p e => .check _ _ _ _ _ _ _ _ r e (by omega)
    exact ⟨t,⟨.ordinary _ _ _ _ _ _ r,v 0 (by omega),Or.inl (.enter _ _ _ _ _ _ r)⟩,
      fun p e => ⟨v _ e.le,v _ e,Or.inl (.tick _ _ _ _ _ _ _ _ r e (by omega))⟩,
      ⟨_,_,_,_,_,_,m,m,r,Or.inl ⟨rfl,hm⟩,rfl⟩⟩

theorem loaded_iff [Fintype Q] [Fintype G] (M : MachineRule Q G) (s : Config Q G)
    (zero : s.head = 0) (m : ℕ) :
    Stops M s ↔ ∃ (Y : Type) (_ : Fintype Y) (B : Reader (Glyph Q G) Y),
      Invariant Vertex (Beginnings s m) Errors (Edge M) (Reads B) := by
  constructor
  · rintro ⟨H,h⟩
    refine ⟨_,inferInstance,timely M H,?_,?_,?_⟩
    · rintro _ ⟨l,a,b,_,r,rfl⟩
      rw [reads_plain _ _ _ _ _ _ _ _ r.1]
      refine ⟨rfl,s.tape,?_⟩
      have eq : splice s (min l (H+H)) s.tape = s := by simp [splice]
      rw [eq,Nat.sub_zero]
      exact timed_from M s zero H h
    · rintro _ ⟨c,l,i,a,j,b,p,q,r,e,rfl⟩
      rw [reads_testing _ _ _ _ _ _ _ _ _ _ r.1 (by omega) (by omega)]
      rintro ⟨_,_,_⟩
      omega
    · intro x y _ _ e
      exact e.elim (timely_forward M H) (fun a => (timely_forward M H a).symm)
  · rintro ⟨Y,fin,B,inv⟩
    by_contra no
    exact Nat.lt_irrefl _ (computation_bound B inv
      (loaded_witness M s zero m (Fintype.card Y) no))

variable [Inhabited G]

def loaded (M : MachineRule Q (Sheet G)) (l : List G) : Config Q (Sheet G) :=
  ⟨M.initial,0,beginSheet l⟩

theorem loaded_stops (M : MachineRule Q (Sheet G)) (l : List G)
    (h : M.zero = (false,default,default)) :
    Stops M (loaded M l) ↔ Halts (loader M l) := by
  obtain ⟨k,hk⟩ := input_ready M l h
  have eq : ∀ i, computation (loader M l) (k+i) =
      (track M (loaded M l) i).map (running l) := by
    intro i
    induction i with
    | zero => exact hk
    | succ i ih =>
      change (computation (loader M l) (k+i)).bind (stepConfig _) =
        ((track M (loaded M l) i).bind (stepConfig _)).map _
      rw [ih]
      cases track M (loaded M l) i with
      | none => rfl
      | some d => exact loader_step M l d
  constructor
  · rintro ⟨i,w⟩
    exact ⟨k+i,by rw [eq,w]; rfl⟩
  · rintro ⟨i,w⟩
    have z := dead_stays w (Nat.le_add_left i k)
    rw [eq] at z
    exact ⟨i,by simpa using z⟩

open Turing PartrecToTM2

theorem loaded_source (p : ℕ → Prop) (hp : REPred p) :
    ∃ (Y R : Type) (_ : Fintype Y) (_ : Inhabited Y) (_ : Fintype R)
      (B : MachineRule R (Sheet Y)) (a b c : Y),
      ∀ n, Stops B (loaded B (a :: b :: List.replicate n c)) ↔ p n := by
  obtain ⟨code,eq⟩ := unary_program p hp
  let _ : Inhabited Λ' := ⟨trNormal code Cont'.halt⟩
  let _ : Fintype K' := ⟨{.main,.aux,.rev,.stack},by intro x; cases x <;> simp⟩
  let N := TM2to1.tr tr
  let T := TM1to0.tr N
  have h := TM1to0.tr_supports N (TM2to1.tr_supports tr (tr_supports code Cont'.halt))
  obtain ⟨a,b,c,word⟩ := input_unary
  refine ⟨TrackAlphabet,_,inferInstance,inferInstance,inferInstance,foldMachine h,a,b,c,?_⟩
  intro n
  let v := trList [2^n]
  let k := K'.main
  have start : TM2.init (Γ := fun _ => Γ') (Λ := Λ') (σ := Option Γ') k v = init code [2^n] := by
    unfold TM2.init init
    congr 1
    funext i
    cases i <;> rfl
  rw [loaded_stops _ _ rfl,← word,load_iff,TM1to0.tr_eval]
  refine (TM2to1.tr_eval_dom tr k v).trans ?_
  unfold TM2.eval
  rw [start,tr_eval]
  exact eq n

end Effective
end Index
