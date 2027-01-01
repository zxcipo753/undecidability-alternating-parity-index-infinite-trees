module
public import Index.Tests
public import Mathlib.Order.FixedPoints

@[expose] public section
namespace Index
variable {X : Type}

def frontier (G : Arena X) (d : ℕ) : (X → Prop) →o (X → Prop) where
  toFun U := Win (Cut G d U) true
  monotone' := by
    intro P S le x
    apply increasing
    intro u v
    apply G.mono
    intro k y
    split
    · exact id
    · exact le y

theorem frontier_fixed {G : Arena X} {d : ℕ} (cap : Bounded G (d+1)) :
    frontier G d (Win G true) = Win G true := by
  funext x
  apply propext
  constructor
  · exact escape (fun _ h => h)
  · intro w
    rcases determined (cut_bounded G d (Win G true)) x with h|h
    · exact h
    · have no : ∀ y, Outcome false (Win G true) y → Win G false y := by
        intro y n
        exact (determined cap y).resolve_left n
      exact False.elim (excludes w (escape no h))

theorem highest_even {G : Arena X} {d : ℕ} (cap : Bounded G (d+1))
    (even : EvenP d = true) : Win G true = (frontier G d).gfp := by
  apply le_antisymm
  · exact (frontier G d).le_gfp (frontier_fixed cap).ge
  · refine (frontier G d).gfp_le ?_
    intro P post x h
    exact resume (U := P) cap even (fun y e => post y e) h

theorem highest_odd {G : Arena X} {d : ℕ} (cap : Bounded G (d+1))
    (odd : EvenP d = false) : Win G true = (frontier G d).lfp := by
  apply le_antisymm
  · apply (frontier G d).le_lfp
    intro P pre x h
    by_contra no
    apply excludes h
    apply resume (U := P) cap odd _ no
    intro y n
    exact (determined (cut_bounded G d P) y).resolve_left (fun w => n (pre y w))
  · exact (frontier G d).lfp_le (frontier_fixed cap).le

-- Scalar elimination at one simultaneous block. Both components may be
-- arbitrary products of complete lattices.
variable {Y : Type} [CompleteLattice X] [CompleteLattice Y]

def inner (F : (X × Y) →o (X × Y)) (x : X) : Y →o Y :=
  ⟨fun y => (F (x,y)).2,fun _ _ h => (F.monotone (Prod.mk_le_mk.mpr ⟨le_rfl,h⟩)).2⟩

def insideLeast (F : (X × Y) →o (X × Y)) : X →o Y where
  toFun x := (inner F x).lfp
  monotone' _ _ h := OrderHom.lfp.monotone
    (fun _ => (F.monotone (Prod.mk_le_mk.mpr ⟨h,le_rfl⟩)).2)

def insideGreatest (F : (X × Y) →o (X × Y)) : X →o Y where
  toFun x := (inner F x).gfp
  monotone' _ _ h := OrderHom.gfp.monotone
    (fun _ => (F.monotone (Prod.mk_le_mk.mpr ⟨h,le_rfl⟩)).2)

def outside (F : (X × Y) →o (X × Y)) (b : X →o Y) : X →o X :=
  ⟨fun x => (F (x,b x)).1,
    fun _ _ h => (F.monotone (Prod.mk_le_mk.mpr ⟨h,b.monotone h⟩)).1⟩

theorem bekic_least (F : (X × Y) →o (X × Y)) :
    let b := insideLeast F
    let a := (outside F b).lfp
    F.lfp = (a,b a) := by
  intro b a
  apply le_antisymm
  · apply F.lfp_le
    exact ⟨(outside F b).map_lfp.le,(inner F a).map_lfp.le⟩
  · apply F.le_lfp
    rintro ⟨u,v⟩ e
    have low : b u ≤ v := (inner F u).lfp_le e.2
    have first : a ≤ u := (outside F b).lfp_le
      ((F.monotone (show (u,b u) ≤ (u,v) from ⟨le_rfl,low⟩)).1.trans e.1)
    exact ⟨first,(b.monotone first).trans low⟩

theorem bekic_greatest (F : (X × Y) →o (X × Y)) :
    let b := insideGreatest F
    let a := (outside F b).gfp
    F.gfp = (a,b a) := by
  intro b a
  apply le_antisymm
  · apply F.gfp_le
    rintro ⟨u,v⟩ e
    have high : v ≤ b u := (inner F u).le_gfp e.2
    have first : u ≤ a := (outside F b).le_gfp
      (e.1.trans (F.monotone (show (u,v) ≤ (u,b u) from ⟨le_rfl,high⟩)).1)
    exact ⟨first,high.trans (b.monotone first)⟩
  · apply F.le_gfp
    exact ⟨(outside F b).map_gfp.ge,(inner F a).map_gfp.ge⟩

end Index
