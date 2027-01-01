module
public import Index.SerialTerm
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

open Effective
variable {S P : Text Q A → Prop} {M : MachineRule Q A}

theorem pass_functional {l : Tree (Option A)} {x : Addr} {t : List A}
    (p : Path treeEdges l x t) (b : Bool) (L : List A → Prop) :
    Pass b treeEdges l L x ↔ L t := by
  induction p generalizing L with
  | done d =>
    refine ⟨?_,.done d⟩
    intro h
    cases h with
    | done _ w => exact w
    | more u => simp [d] at u
  | @more x y a t d s p ih =>
    change y = false::x at s
    subst y
    constructor
    · intro h
      cases h with
      | done u => simp [d] at u
      | @more _ _ _ T u r n =>
        rw [d] at u
        cases u
        have m : T (false::x) := by
          cases b
          · exact r _ rfl
          · obtain ⟨_,rfl,t⟩ := r
            exact t
        exact (ih _).mp (n _ m)
    · intro v
      refine .more d (S := (· = false::x)) ?_ ?_
      · cases b
        · exact fun _ => id
        · exact ⟨_,rfl,rfl⟩
      · rintro _ rfl
        exact (ih _).mpr v

def oneWord (d : Word Q A) : Leaf Addr Q A :=
  ⟨treeEdges,tree_serial,[],fun u => d[u.length]?⟩

theorem word_path (d : Word Q A) : Path treeEdges (oneWord d).l [] d := by
  suffices ∀ (z t : Word Q A) (u : Addr), d = z ++ t → u.length = z.length →
      Path treeEdges (oneWord d).l u t from this [] d [] rfl rfl
  intro z t
  induction t generalizing z with
  | nil =>
    intro u h k
    apply Path.done
    simp [oneWord,h,k]
  | cons a t ih =>
    intro u h k
    refine Path.more (y := false::u) ?_ rfl (ih (z ++ [a]) _ (by simp [h]) (by simp [k]))
    simp [oneWord,h,k]

def asCall : Expression (up J) Q A → Call J Addr Q A
  | .leaf d => .leaf (oneWord d)
  | .neg t => .neg (asCall t)
  | .call b g f => .game b (treeField g) (fun u => asCall (f u))

theorem all_tree (L : Word Q A → Prop) (t : Expression (up J) Q A) :
    All L (asCall t) ↔ AllLeaves L t := by
  induction t with
  | leaf d => exact pass_functional (word_path d) false L
  | neg t ih => exact ih
  | call b g f ih => exact forall_congr' ih

theorem may_tree (Y : Word Q A → Bool → Prop) (t : Expression (up J) Q A) (i : Bool) :
    may Y (asCall t) i ↔ Possible Y t i := by
  induction t generalizing i with
  | leaf d => exact pass_functional (word_path d) i (fun d => Y d i)
  | neg _ ih => exact ih _
  | call _ _ _ ih => simp only [asCall,may,Possible,ih,outcome_tree]

theorem forced_tree (M : MachineRule Q A) (t : Expression (up J) Q A) (i : Bool) :
    must M (Starts M) i (asCall t) ↔ Forced M i t := by
  simp only [must,Forced,all_tree,may_tree]
  rfl

inductive Rises : Call J X Q A → Call J X Q A → Prop where
  | leaf {e : Edges X} {h : FullEdges e} {x : X} {l k : X → Block (Glyph Q A)}
      (a : ∀ y, blockOrder (l y) (k y)) :
      Rises (.leaf ⟨e,h,x,l⟩) (.leaf ⟨e,h,x,k⟩)
  | neg {t u : Call J X Q A} (a : Rises t u) : Rises (.neg t) (.neg u)
  | merge {f g : X → Call J X Q A} (a : ∀ y, Rises (f y) (g y)) : Rises (.merge f) (.merge g)
  | game {f g : X → Call J X Q A} {F : Field J X} {b : Bool}
      (a : ∀ y, Rises (f y) (g y)) : Rises (.game b F f) (.game b F g)

theorem pass_grows {b : Bool} {x : X} {l k : X → Block A}
    (m : ∀ y, blockOrder (l y) (k y)) {U V : Display A → Prop}
    (s : ∀ d f, Grows d f → U d → V f) (p : Pass b e l U x) : Pass b e k V x := by
  induction p generalizing V with
  | @done P x u v =>
    have g := m x
    rw [u] at g
    cases h : k x with
    | none => exact .done h (s [] [] .nil v)
    | some => rw [h] at g; contradiction
  | @more P x a T u r _ ih =>
    have g := m x
    rw [u] at g
    cases h : k x with
    | none => rw [h] at g; contradiction
    | some w =>
      rw [h] at g
      exact .more h r (fun y j => ih y j (fun d f a' => s (a::d) (w::f) (.cons g a')))

theorem may_grows {t u : Call J X Q A} (h : Rises t u) (P : Text Q A → Prop) :
    ∀ i, may (bit P) t i → may (bit P) u i := by
  induction h with
  | leaf m => exact fun _ => pass_grows m (fun _ _ r => bit_grows r)
  | neg _ ih => exact fun i => ih (!i)
  | merge _ ih => exact join_mono ih
  | game _ ih =>
    rintro i ⟨d,a,w⟩
    exact ⟨d,fun x => ih x _ (a x),w⟩

theorem success_grows {t u : Call J X Q A} (h : Rises t u) (C : Panel J K) (P : Text Q A → Prop) :
    ∀ i, succeeds C P t i → succeeds C P u i := by
  induction h with
  | leaf m => exact fun _ => pass_grows m (fun _ _ r => bit_grows r)
  | neg _ ih => exact fun i => ih (!i)
  | merge _ ih => exact join_mono ih
  | game _ ih => exact fun _ => select_at_mono _ _ _ _ _ ih

theorem all_grows {t u : Call J X Q A} (h : Rises t u) :
    All Enlarged t → All Enlarged u := by
  induction h with
  | leaf m =>
    exact pass_grows m (fun _ _ r ⟨x,a,s⟩ => ⟨x,a,support_grows r s⟩)
  | neg _ ih => exact ih
  | merge _ ih | game _ ih => exact fun a x => ih x (a x)

theorem serial_no_meet (h : Invariant Vertex S Errors (Edge M) P)
    (u t f : Call J X Q A) (a : All Enlarged u)
    (v : must M S false t) (w : must M S true f) (r : Rises u t) (s : Rises u f) : False := by
  obtain ⟨i,k⟩ := may_total (fun _ => bit_exists P) u a
  exact Bool.false_ne_true ((v.2 _ ((unique_call h t v.1).2 _ (may_grows r P i k))).symm.trans
    (w.2 _ ((unique_call h f w.1).2 _ (may_grows s P i k))))

theorem unconditional_no_meet (M : MachineRule Q A) (init : Config Q A) (bound : ℕ)
    (u t f : Call J X Q A) (a : All Enlarged u)
    (v : must M (Beginnings init bound) false t) (w : must M (Beginnings init bound) true f)
    (r : Rises u t) (s : Rises u f) : False :=
  serial_no_meet (loaded_balance_from M init bound) u t f a v w r s

-- The halting invariant and the finite controls are chosen once,
-- before any carrier, branching family, or term is given.
theorem halting_calls [Fintype Q] [Fintype A] (high : 3 ≤ J.width) (width : 3 ≤ K.width)
    (M : MachineRule Q A) (init : Config Q A) (bound : ℕ) (zero : init.head = 0)
    (h : Effective.Stops M init) :
    ∃ (Z : Type) (_ : Fintype Z) (B : Reader (Glyph Q A) Z) (C : Panel J K),
      (∀ i, Tested K i (fun d => bit (Reads B) d i)) ∧
      ∀ X : Type, Covers (All Enlarged : Call J X Q A → Prop) (must M (Beginnings init bound))
        (fun i t => All Enlarged t ∧ succeeds C (Reads B) t i) ∧
        ∀ t u : Call J X Q A, Rises t u → ∀ i,
          succeeds C (Reads B) t i → succeeds C (Reads B) u i := by
  obtain ⟨Z,f,B,v⟩ := (loaded_iff M init zero bound).mp h
  obtain ⟨C⟩ := panel_exists high width
  exact ⟨Z,f,B,C,invariant_paths K B,fun _ => ⟨call_cover C v,fun _ _ a => success_grows a C _⟩⟩

end SerialProof
end Index

