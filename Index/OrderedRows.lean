module
public import Index.ClockRows
public import Index.InkNumbers
public import Index.OrderedCover
@[expose] public section
namespace Index
namespace OrderedGraph
open SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J K : Band} {W : Type} {X A I Q Z : Type} {e : Edges X} {l : X → Ink K W} {x : X}
open Effective
abbrev Annotated (J : Band) (W : Type) := Ink J W × Claims
theorem errors_read (J : Band) (Q G : Type) [Fintype Q] [Fintype G] : Recognizes (larger J) (endInk J Q (Sheet G)) := by
    obtain ⟨S,f,B,e⟩ := tagged_regular (build_errors Q (Sheet G))
    refine iff_language (print_exact (larger J) J B) ?_
    intro t
    apply exists_congr
    intro d
    simp only [e,Tagged]
    exact and_congr_left fun _ => ⟨fun ⟨_,⟨i,x,l,rfl⟩,p⟩ => ⟨i,x,l,p⟩,
      fun ⟨i,x,l,p⟩ => ⟨_,⟨i,x,l,rfl⟩,p⟩⟩

variable {G : Type} [Listable Q] [Listable G] [Inhabited G] [Fintype Q] [Fintype G]
    (M : MachineRule Q (Sheet G)) (a b c : G)

def front {Y : Type} (J : Band) (w : List (Sym Y)) : Page J Y → Prop :=
  w.foldr (growRow J) (fun _ => True)

theorem front_test {Y : Type} (J : Band) (w : List (Sym Y)) :
    Recognizes (larger J) (front J w) := by
  induction w with
  | nil => exact root_letter _ (fun _ => True)
  | cons z w ih =>
    have h : Recognizes (larger J) (fun t => t = white J Y) :=
      ⟨_,inferInstance,everywhere _ (· = (.inl (pad J) : Ink J Y)),(),fun t =>
        (all_exact _ _ t).trans ⟨fun f => funext f,by rintro rfl; exact fun _ => rfl⟩⟩
    exact inter (inter (root_letter (larger J) (fun a : Ink J Y => a = .inr (fun b => orderSym b z))) (descend h true)) (descend ih false)

def auditFlag (J : Band) : Flag → SheetTree J Q (Sheet G) → Prop
  | none => endInk J Q (Sheet G)
  | some (i,none) => front J (tagWord i (opening M a b))
  | some (i,some false) => front J [.inl (i,cell Q c)]
  | some (i,some true) => rowPrefix J [] (TaggedTail (cell Q (default : G)) i)

theorem flag_test (J : Band) (j : Flag) : Recognizes (larger J) (auditFlag M a b c J j) := by
  rcases j with _ | ⟨i,_ | (_|_)⟩
  · exact errors_read J Q G
  · exact front_test _ _
  · exact front_test _ _
  · let al : Listing (Ink J (Glyph Q (Sheet G))) := ⟨Finset.univ.toList,by simp,inferInstance⟩
    obtain ⟨k,h⟩ := ink_empty_code J al _ (tail_tags (cell Q (default : G)) i)
    rw [show auditFlag M a b c J (some (i,some true)) = _ from h.symm]
    exact fixed_language (fixedCode al (.inl (pad J)) (larger J) k)

def soundFlags (t : Tree (Annotated J (Glyph Q (Sheet G)))) :=
  ∀ u j, (t u).2 j → auditFlag M a b c J j (subtree (Prod.fst ∘ t) u)

theorem sound_flags_test (J : Band) : Recognizes (larger J) (soundFlags M a b c (J := J)) := by
  let L := fun j (t : Tree (Annotated J (Glyph Q (Sheet G)))) => (t []).2 j → auditFlag M a b c J j (Prod.fst ∘ t)
  have each (j) : Recognizes (larger J) (L j) := by
    obtain ⟨Y,f,B,q,h⟩ := flag_test M a b c J j
    have v : Recognizes (larger J) (fun t : Tree (Annotated J (Glyph Q (Sheet G))) =>
        auditFlag M a b c J j (Prod.fst ∘ t)) :=
      ⟨_,f,pull B Prod.fst,q,fun t => h (Prod.fst ∘ t)⟩
    exact iff_language (union_test (root_letter _ (fun y => ¬ y.2 j)) v)
      (fun t => by simp [L,imp_iff_not_or])
  let F : Positive Flag := ⟨fun P => ∀ j, P j,fun _ _ h w j => h _ (w j)⟩
  exact local_everywhere (positive_closure each F)

omit [Listable G] [Fintype Q] [Fintype G]

def claimAt (n : ℕ) (t : SheetTree J Q (Sheet G)) (u : Addr) : Claims
  | some (i,none) => inkRow J M a b c i n (subtree t u)
  | j => auditFlag M a b c J j (subtree t u)

def timedPart (J : Band) (Q : Type) [Listable Q] (c : G) (i : Bool) (n : ℕ) :=
  rowPrefix J (List.replicate n (.inl (i,cell Q c))) (TaggedTail (cell Q (default : G)) i)

theorem tick_read (t : SheetTree J Q (Sheet G)) (p : Tree Claims) (i : Bool)
    (r : ∀ u v, p u (some (i,some v)) ↔ auditFlag M a b c J (some (i,some v)) (subtree t u))
    (n : ℕ) (u : Addr) :
    SerialProof.holds treeEdges p (SerialProof.tick i n) u ↔ timedPart J Q c i n (subtree t u) := by
  induction n generalizing u with
  | zero => exact r u true
  | succ n ih =>
    simp only [SerialProof.tick,SerialProof.holds,treeEdges,forall_eq,r,ih,timedPart,List.replicate_succ,grow_eq,
      auditFlag,front,List.foldr,growRow,descend_twice,List.singleton_append,and_true]

theorem row_read (t : SheetTree J Q (Sheet G)) (n : ℕ) (i : Bool) (u : Addr) :
    inkRow J M a b c i n (subtree t u) ↔
    auditFlag M a b c J (some (i,none)) (subtree t u) ∧
      timedPart J Q c i n (subtree t (false::false::false::u)) := by
  simp only [inkRow,opening,tagWord,List.map,List.cons_append,List.nil_append,grow_eq,
    auditFlag,front,List.foldr,growRow,timedPart,descend_twice,
    and_true,and_assoc]

theorem claim_ok (n : ℕ) (t : SheetTree J Q (Sheet G)) :
    soundFlags M a b c (fun u => (t u,claimAt M a b c n t u)) ∧
    checked treeEdges (claimAt M a b c n t) (clockTest n) := by
  constructor
  · intro u j
    rcases j with _|⟨i,_|v⟩
    · exact id
    · exact fun h => ((row_read M a b c t n i u).mp h).1
    · exact id
  · rw [tree_clock]
    intro u i h
    exact (tick_read M a b c t _ i (fun _ _ => Iff.rfl) _ _).mpr
      ((row_read M a b c t n i u).mp h).2

theorem clock_sound (n : ℕ) (t : Tree (Annotated J (Glyph Q (Sheet G)))) (h : soundFlags M a b c t)
    (w : checked treeEdges (Prod.snd ∘ t) (clockTest n)) (u : Addr) (j : Flag) :
    (t u).2 j → claimAt M a b c n (Prod.fst ∘ t) u j := by
  rcases j with _|⟨i,_|v⟩
  · exact h _ _
  · intro k
    apply (row_read M a b c _ n i u).mpr
    refine ⟨h _ _ k,?_⟩
    have r := (tree_clock _ _).mp w u i k
    apply (tick_read M a b c _ (claimAt M a b c n (Prod.fst ∘ t)) i (fun _ _ => Iff.rfl) _ _).mp
    generalize false :: false :: false :: u = y at r ⊢
    clear w k
    induction n generalizing y with
    | zero => exact h _ _ r
    | succ n ih =>
      simp only [SerialProof.tick,SerialProof.holds,treeEdges,forall_eq] at r ⊢
      refine ⟨h _ _ r.1,?_⟩
      have z := ih _ r.2
      exact (tick_read M a b c _ _ i (fun _ _ => Iff.rfl) _ _).mpr
        ((tick_read M a b c _ _ i (fun _ _ => Iff.rfl) _ _).mp z)
  · exact h _ _

end OrderedGraph
end Index
