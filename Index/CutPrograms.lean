module
public import Index.FinitePrograms
public import Index.Solve
@[expose] public section
namespace Index
namespace Effective

abbrev Cell := ℕ × ℕ
abbrev RowSet := List Cell
abbrev Stack := List RowSet
abbrev Task := ℕ × Stack
abbrev Results := List (Task × RowSet)

def calls (l : RowSet) (t : Task) :=
  bif decide (t.1 = 0) then ([] : List Task)
  else (subsets l).map fun u => (t.1 - 1, u :: t.2)

def respond (l : RowSet) (t : Task) (r : Results) (x : Cell) :=
  let p := EvenP (t.1 - 1)
  let hit := (subsets l).any fun u =>
    decide (u.contains x = p) && l.all fun y =>
      !decide (u.contains y = p) ||
        decide (((r.lookup (t.1 - 1, u :: t.2)).getD []).contains y = p)
  bif hit then p else !p

def answers (l : RowSet) (b : Stack → Cell → Bool) : ℕ → Stack → RowSet
  | 0, v => l.filter (b v)
  | d+1, v => l.filter (respond l (d+1,v)
      ((calls l (d+1,v)).map (fun s => (s,answers l b d s.2))))

def solve (l : RowSet) (b : Stack → Cell → Bool) (d : ℕ) (x : Cell) :=
  (answers l b d []).contains x

set_option maxHeartbeats 2000000

theorem respond_rec :
    Primrec (fun z : RowSet × Task × Results × Cell => respond z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold respond EvenP
  dsimp only
  program

theorem answers_rec {P : Type} [Primcodable P] {l : P → RowSet} {b : P → Stack → Cell → Bool}
    (hl : Primrec l) (hb : Primrec (fun z : P × Stack × Cell => b z.1 z.2.1 z.2.2)) :
    Primrec (fun z : P × Task => answers (l z.1) (b z.1) z.2.1 z.2.2) := by
  let f := fun a (t : Task) => (t,answers (l a) (b a) t.1 t.2)
  let g := fun a (z : Task × Results) => some (z.1,
    bif decide (z.1.1 = 0) then (l a).filter (b a z.1.2)
    else (l a).filter (respond (l a) z.1 z.2))
  have pc : Primrec₂ (fun a t => calls (l a) t) := by
    unfold Primrec₂ calls
    program
    exact hl.comp .fst
  have pg : Primrec₂ g := by
    unfold Primrec₂ g
    apply someP
    apply Primrec.pair
    · exact fstP .snd
    apply Primrec.cond
    · program
    · apply filterP (hl.comp .fst)
      exact hb.comp ((fstP .fst).pair ((sndP (fstP (sndP .fst))).pair .snd))
    · apply filterP (hl.comp .fst)
      exact respond_rec.comp ((hl.comp (fstP .fst)).pair
        ((fstP (sndP .fst)).pair ((sndP (sndP .fst)).pair .snd)))
  have pf : Primrec₂ f := by
    apply Primrec.nat_omega_rec f (m := fun _ t => t.1) (Primrec.fst.comp .snd).to₂ pc pg
    · intro a t t' e
      rcases t with ⟨_|n,v⟩
      · simp [calls] at e
      · simp [calls] at e
        obtain ⟨u,_,rfl⟩ := e
        exact Nat.lt_succ_self _
    · rintro a ⟨_|n,v⟩
      · rfl
      · simp only [g,f,answers,Nat.succ_ne_zero,decide_false,Bool.cond_false]
        congr 4
        apply List.map_congr_left
        intro t h
        simp [calls] at h
        obtain ⟨u,_,rfl⟩ := h
        rfl
  exact sndP (pf.comp .fst .snd)

end Effective
end Index
