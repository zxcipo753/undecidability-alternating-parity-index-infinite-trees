module
public import Index.PositiveSynthesis
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

abbrev Move := ℕ × ℕ × Option Bool
abbrev Program := ℕ × ℕ × List (Duo × Option Move)
abbrev Memory := Bool × ℕ × ℕ × List Duo

def fetch (u : Program) (q a : ℕ) := (u.2.2.lookup (q,a)).getD none
def scanTape (u : Program) (x : Memory) (i : ℕ) := (x.2.2.2.lookup i).getD u.2.1
def tick (u : Program) (x : Memory) : Memory :=
  let h := x.2.2.1
  let r := fetch u x.2.1 (scanTape u x h)
  let z := r.getD (0,0,none)
  (x.1 && r.isSome,z.1,moveHead h z.2.2,(h,z.2.1)::x.2.2.2)

def history (u : Program) : ℕ → Memory
  | 0 => (true,u.1,0,[])
  | n+1 => tick u (history u n)

theorem move_rec : Primrec₂ moveHead := by
  have h : Primrec₂ (fun n (d : Option Bool) =>
      bif d.isSome then (bif d.getD false then n+1 else n-1) else n) := by
    unfold Primrec₂
    program
  apply h.of_eq
  rintro n (_|(_|_)) <;> rfl

theorem history_rec : Primrec₂ history := by
  have h : Primrec₂ (fun (u : Program) (p : ℕ × Memory) => tick u p.2) := by
    unfold Primrec₂ tick fetch scanTape
    dsimp only
    repeat' first | program_step | apply move_rec.comp
  apply (Primrec.nat_rec (show Primrec (fun u : Program => ((true,u.1,0,[]) : Memory)) by program) h).of_eq
  intro u n
  induction n with
  | zero => rfl
  | succ n ih => rw [history,← ih]

def terminal (n : ℕ) := ∃ k, (history (unpackN n) k).1 = false

theorem terminal_re : REPred terminal := by
  apply search_re (f := fun n k => !(history (unpackN n) k).1)
    (notP (fstP (history_rec.comp (unpackP .fst) .snd))).to₂
  intro n
  simp [terminal]

variable (s : Listing Q) (g : Listing H) (M : MachineRule Q H)

def operation (z : Q × H × Option Bool) : Move := (letterId s z.1,letterId g z.2.1,z.2.2)

def machine (s : Listing Q) (g : Listing H) (M : MachineRule Q H) : Program :=
  (letterId s M.initial,letterId g M.zero,((listPair s g).states.map fun z =>
    ((letterId s z.1,letterId g z.2),(M.rule z.1 z.2).map (operation s g))))

theorem fetch_machine (q : Q) (a : H) :
    fetch (machine s g M) (letterId s q) (letterId g a) = (M.rule q a).map (operation s g) := by
  suffices ∀ l : List (Q × H), (q,a) ∈ l →
      (l.map fun z => ((letterId s z.1,letterId g z.2),(M.rule z.1 z.2).map
        (operation s g))).lookup (letterId s q,letterId g a) =
        some ((M.rule q a).map (operation s g)) by
    unfold fetch machine
    simp only [this _ ((listPair s g).all (q,a)),Option.getD_some]
  intro l
  induction l with
  | nil => simp
  | cons z l ih =>
    rcases z with ⟨u,v⟩
    intro p
    simp only [List.map_cons,List.lookup]
    split
    · next h =>
      simp only [beq_iff_eq,Prod.mk.injEq,(letter_inj s).eq_iff,(letter_inj g).eq_iff] at h
      obtain ⟨rfl,rfl⟩ := h
      rfl
    · next h =>
      apply ih
      exact (List.mem_cons.mp p).resolve_left (by intro e; cases e; simp at h)

def corresponds (x : Memory) : Option (Config Q H) → Prop
  | none => x.1 = false
  | some c => x.1 = true ∧ x.2.1 = letterId s c.control ∧ x.2.2.1 = c.head ∧
      ∀ i, scanTape (machine s g M) x i = letterId g (c.tape i)

theorem history_exact (k : ℕ) :
    corresponds s g M (history (machine s g M) k) (computation M k) := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,fun _ => rfl⟩
  | succ k ih =>
    rw [history]
    change corresponds _ _ _ _ ((computation M k).bind (stepConfig M))
    generalize history (machine s g M) k = x at *
    cases e : computation M k with
    | none =>
      rw [e,corresponds] at ih
      simp [corresponds,tick,ih]
    | some c =>
      rw [e,corresponds] at ih
      obtain ⟨l,q,h,t⟩ := ih
      simp only [Option.bind_some,stepConfig,tick,l,q,h,t,fetch_machine]
      cases m : M.rule c.control (c.tape c.head) with
      | none => rfl
      | some z =>
        refine ⟨rfl,rfl,rfl,?_⟩
        intro i
        change (((c.head,letterId g z.2.1)::x.2.2.2).lookup i).getD (letterId g M.zero) =
          letterId g (if i = c.head then z.2.1 else c.tape i)
        by_cases b : i = c.head
        · simp [b,List.lookup]
        · have ne : (i == c.head) = false := by simp [b]
          simpa [List.lookup,b,ne] using
            (show (x.2.2.2.lookup i).getD (letterId g M.zero) = _ from t i)

theorem machine_halts : terminal (code (machine s g M)) ↔ Halts M := by
  unfold terminal Halts
  rw [unpack_code]
  apply exists_congr
  intro k
  have a := history_exact s g M k
  cases e : computation M k <;> rw [e,corresponds] at a
  · exact ⟨fun _ => rfl,fun _ => a⟩
  · simp [a.1]

end Uniform
end Effective
end Index
