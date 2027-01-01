module
public import Index.FoldTape
@[expose] public section
namespace Index
open Turing
variable {G Q : Type}

def Occurs (M : MachineRule Q G) (c : Config Q G) := ∃ t, computation M t = some c

theorem occurs_next {M : MachineRule Q G} {c d : Config Q G}
    (h : Occurs M c) (s : stepConfig M c = some d) : Occurs M d := by
  obtain ⟨t,r⟩ := h
  refine ⟨t+1,?_⟩
  change (computation M t).bind _ = _
  rw [r]
  exact s

theorem occurs_end {M : MachineRule Q G} {c : Config Q G}
    (h : Occurs M c) (s : stepConfig M c = none) : Halts M := by
  obtain ⟨t,r⟩ := h
  refine ⟨t+1,?_⟩
  change (computation M t).bind _ = _
  rw [r]
  exact s

theorem visited {M : MachineRule Q G} {t : ℕ} {c : Config Q G}
    (h : computation M t = some c) : c.head ≤ t ∧ ∀ i, t ≤ i → c.tape i = M.zero := by
  induction t generalizing c with
  | zero =>
    cases Option.some.inj (show some (initialConfig M) = some c from h)
    exact ⟨le_rfl,fun _ _ => rfl⟩
  | succ n ih =>
    change (computation M n).bind (stepConfig M) = some c at h
    obtain ⟨d,a,s⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,k⟩ := ih a
    obtain ⟨⟨q,x,b⟩,_,rfl⟩ := Option.map_eq_some_iff.mp s
    constructor
    · cases b with
      | none => exact Nat.le_succ_of_le p
      | some b => cases b <;> simp [moveHead] <;> omega
    · intro i e
      exact (ite_eq_right (show i ≠ d.head by omega)).trans (k i (by omega))

abbrev Load (Q : Type) (n : ℕ) := Option (Fin (n+1)) ⊕ Q

variable [Inhabited G]
def beginSheet (l : List G) (i : ℕ) : Sheet G := (origin i,l.getI i,default)

def loader (M : MachineRule Q (Sheet G)) (l : List G) : MachineRule (Load Q l.length) (Sheet G) where
  initial := .inl (some 0)
  zero := M.zero
  rule q x := match q with
    | .inr r => (M.rule r x).map (fun z => (.inr z.1,z.2))
    | .inl none => if x.1 then some (.inr M.initial,x,none) else some (.inl none,x,some false)
    | .inl (some i) =>
      if h : i.val < l.length then
        some (.inl (some ⟨i.val+1,Nat.succ_lt_succ h⟩),beginSheet l i.val,some true)
      else some (.inl none,beginSheet l i.val,none)

def loading (M : MachineRule Q (Sheet G)) (l : List G) (j : ℕ) : ℕ → Sheet G :=
  fun i => if i < j then beginSheet l i else M.zero

theorem load_at (M : MachineRule Q (Sheet G)) (l : List G) (j : ℕ) (h : j ≤ l.length) :
    Occurs (loader M l) ⟨.inl (some ⟨j,Nat.lt_succ_of_le h⟩),j,loading M l j⟩ := by
  induction j with
  | zero =>
    refine ⟨0,?_⟩
    change some (initialConfig _) = _
    simp [initialConfig,loader]
    funext i
    simp [loading]
  | succ j ih =>
    apply occurs_next (ih (by omega))
    have a : j < l.length := h
    simp only [stepConfig,loader,dite_eq_left a,Option.map_some,moveHead]
    congr 2
    funext i
    by_cases b : i = j
    · subst i; simp [loading]
    · have e : i < j+1 ↔ i < j := by omega
      simp [loading,b,e]

theorem return_at (M : MachineRule Q (Sheet G)) (l : List G) (n : ℕ)
    (seen : Occurs (loader M l) ⟨.inl none,n,beginSheet l⟩) :
    Occurs (loader M l) ⟨.inr M.initial,0,beginSheet l⟩ := by
  induction n with
  | zero =>
    apply occurs_next seen
    simp only [stepConfig,loader,show (beginSheet l 0).1 = true from rfl,ite_true,Option.map_some,moveHead]
    congr 2
    funext i
    by_cases b : i = 0 <;> simp [b]
  | succ n ih =>
    apply ih
    apply occurs_next seen
    simp only [stepConfig,loader,show (beginSheet l (n+1)).1 = false from rfl,Bool.false_eq_true,
      ite_false,Option.map_some,moveHead,Nat.add_sub_cancel]
    congr 2
    funext i
    by_cases b : i = n+1 <;> simp [b]

theorem input_ready (M : MachineRule Q (Sheet G)) (l : List G) (blank : M.zero = (false,default,default)) :
    Occurs (loader M l) ⟨.inr M.initial,0,beginSheet l⟩ := by
  apply return_at M l l.length
  apply occurs_next (load_at M l _ le_rfl)
  simp only [stepConfig,loader,dite_eq_right (Nat.lt_irrefl l.length),Option.map_some,moveHead]
  congr 2
  funext i
  rcases lt_trichotomy i l.length with b|b|b
  · simp [loading,b,b.ne]
  · subst i; simp
  · simp [loading,b.ne',b.not_gt,blank,beginSheet,origin,show i ≠ 0 by omega,
      List.getI_eq_getElem?_getD]

end Index
