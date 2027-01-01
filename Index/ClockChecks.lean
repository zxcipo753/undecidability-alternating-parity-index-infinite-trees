module
public import Index.RawCover
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

open Effective
abbrev Flag := Option (Bool × Option Bool)
abbrev Claims := Flag → Prop
abbrev Annotated (J : Band) := Letter J × Claims

def obligation (B : Test J A Q) (q : Q) : Test J A (Option Q) where
  delta r a P := match r with
    | none => B.delta q a (fun w => P (w.1,some w.2.1,w.2.2)) ∧
      ∀ d, P (d,none,sink J true)
    | some y => B.delta y a (fun w => P (w.1,some w.2.1,w.2.2))
  mono r _ _ _ h := by
    cases r
    · exact fun g => ⟨B.mono _ _ _ _ (fun _ => h _) g.1,fun i => h _ (g.2 i)⟩
    · exact B.mono _ _ _ _ (fun _ => h _)

theorem local_everywhere {L : Tree A → Prop} (r : Recognizes J L) :
    Recognizes J (fun t => ∀ u, L (subtree t u)) := by
  obtain ⟨Q,f,B,q,h⟩ := r
  refine ⟨_,inferInstanceAs (Fintype (Option Q)),obligation B q,none,fun t => ?_⟩
  let H := run (obligation B q) t
  have eq (u : Addr) : Win H true (u,some q) ↔ L (subtree t u) := by
    rw [subtree_exact,← h]
    exact embed (run_bound _ _) (fun z => (z.1,some z.2))
      (by rintro ⟨_,_⟩ ⟨_,_⟩; simp) (fun _ _ => Iff.rfl) ([],q)
  let a := fun u => L (subtree t u)
  refine Iff.trans ?_ (all_exact J id a)
  refine restrict_game (G := run (everywhere J id) a) (run_bound (obligation B q) t)
    (fun z => (z.1,none)) ?_ ?_ ([],())
  · intro z P k s
    exact ⟨(eq _).mp ((one_step (run_bound _ _) _).mpr
      (H.mono (z.1,some q) P _ k s.1)),s.2⟩
  · intro z P k s
    exact ⟨H.mono (z.1,some q) _ _ k ((one_step (run_bound _ _) _).mp
      ((eq _).mpr s.1)),s.2⟩

variable {G : Type} [Listable Q] [Listable G] [Inhabited G]
    (M : MachineRule Q (Sheet G)) (a b c : G)

def front {Y : Type} [Listable Y] (J : Band) (w : List (Sym Y)) : Board J → Prop :=
  w.foldr (Effective.letterStep J) (fun _ => True)

theorem front_test {Y : Type} [Listable Y] (J : Band) (w : List (Sym Y)) :
    Recognizes (larger J) (front J w) := by
  induction w with
  | nil => exact root_letter _ (fun _ => True)
  | cons z w ih =>
    exact inter (inter (root_letter _ (· = pad J))
      (descend (fixed_language (exactSideCode J z)) true)) (descend ih false)

def auditFlag (J : Band) : Flag → Board J → Prop
  | none => Compile.Negatives J M
  | some (i,none) => front J (tagWord i (opening M a b))
  | some (i,some false) => front J [.inl (i,cell Q c)]
  | some (i,some true) => PrefixLang J [] (TaggedTail (cell Q (default : G)) i)

theorem flag_test (J : Band) (j : Flag) : Recognizes (larger J) (auditFlag M a b c J j) := by
  rcases j with _ | ⟨i,_ | (_|_)⟩
  · exact fixed_language (errorCode J M)
  · exact front_test _ _
  · exact front_test _ _
  · obtain ⟨k,h⟩ := empty_code J _ (tail_tags (cell Q (default : G)) i)
    exact iff_language (fixed_language (boardCode J k)) (fun t => iff_of_eq (congrFun h t))

def soundFlags (t : Tree (Annotated J)) :=
  ∀ u j, (t u).2 j → auditFlag M a b c J j (subtree (Prod.fst ∘ t) u)

theorem sound_flags_test (J : Band) : Recognizes (larger J) (soundFlags M a b c (J := J)) := by
  let L := fun j (t : Tree (Annotated J)) => (t []).2 j → auditFlag M a b c J j (Prod.fst ∘ t)
  have each (j) : Recognizes (larger J) (L j) := by
    obtain ⟨Y,f,B,q,h⟩ := flag_test M a b c J j
    have v : Recognizes (larger J) (fun t : Tree (Annotated J) =>
        auditFlag M a b c J j (Prod.fst ∘ t)) :=
      ⟨_,f,pull B Prod.fst,q,fun t => h (Prod.fst ∘ t)⟩
    exact iff_language (union_test (root_letter _ (fun y => ¬ y.2 j)) v)
      (fun t => by simp [L,imp_iff_not_or])
  let F : Positive Flag := ⟨fun P => ∀ j, P j,fun _ _ h w j => h _ (w j)⟩
  exact local_everywhere (positive_closure each F)

end SerialProof
end Index
