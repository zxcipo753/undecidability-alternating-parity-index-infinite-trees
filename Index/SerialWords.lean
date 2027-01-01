module
public import Index.SerialTransfer
public import Index.DisplayedTerms
public import Index.InkReader
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

-- At a continuation the same set of states is offered to all realizations.
-- The two inductive rules deliberately give no way to accept an endless word.
abbrev Slots (A : Type) := Sym A → Prop
abbrev Block (A : Type) := Option (Slots A)

inductive Pass (b : Bool) (e : Edges X) (l : X → Option A) : (List A → Prop) → X → Prop where
  | done {P : List A → Prop} {x : X} (stop : l x = none) (ok : P []) : Pass b e l P x
  | more {P : List A → Prop} {x : X} {a : A} {S : X → Prop} (tag : l x = some a)
      (pick : realize b e false x S) (go : ∀ y, S y → Pass b e l (fun t => P (a::t)) y) : Pass b e l P x

theorem realize_mono {b d : Bool} {x : X} {P R : X → Prop}
    (h : ∀ y, e d x y → P y → R y) :
    realize b e d x P → realize b e d x R := by
  cases b
  · exact fun a y r => h y r (a y r)
  · exact fun ⟨y,r,v⟩ => ⟨y,r,h y r v⟩

variable {b : Bool} {l : X → Option A} {P R : List A → Prop} {x : X}

theorem pass_mono (m : ∀ t, P t → R t) (h : Pass b e l P x) : Pass b e l R x := by
  induction h generalizing R with
  | done d w => exact .done d (m _ w)
  | @more P x a S d z _ ih =>
    exact .more d z (fun y u => ih y u (fun t => m (a::t)))

inductive Path (e : Edges X) (l : X → Option A) : X → List A → Prop where
  | done {x : X} (stop : l x = none) : Path e l x []
  | more {x y : X} {a : A} {t : List A} (tag : l x = some a) (step : e false x y) (rest : Path e l y t) :
      Path e l x (a::t)

theorem pass_all (h : Pass false e l P x) :
    ∀ t, Path e l x t → P t := by
  intro t p
  induction p generalizing P with
  | done d =>
    cases h with
    | done _ w => exact w
    | more u => simp [d] at u
  | more d r _ ih =>
    cases h with
    | done u => simp [d] at u
    | more u w next =>
      rw [d] at u
      cases u
      exact ih (next _ (w _ r))

theorem pass_some : Pass true e l P x ↔ ∃ t, Path e l x t ∧ P t := by
  constructor
  · intro h
    induction h with
    | done d w => exact ⟨[],.done d,w⟩
    | more d w _ ih =>
      obtain ⟨y,r,v⟩ := w
      obtain ⟨t,p,h⟩ := ih y v
      exact ⟨_,.more d r p,h⟩
  · rintro ⟨t,p,w⟩
    induction p generalizing P with
    | done d => exact .done d w
    | @more x y a t d r p ih => exact .more d (S := fun z => z = y) ⟨y,r,rfl⟩ (by rintro _ rfl; exact ih (P := fun z => P (a::z)) w)

-- A path check for an arbitrary finite nondeterministic reader.
structure Scan (A Q : Type) where
  next : Q → A → Q → Prop
  final : Q → Prop

def advance (B : Scan A Q) (s : Q → Prop) (a : A) (q : Q) :=
  ∃ r, s r ∧ B.next r a q

def finish (B : Scan A Q) (s : Q → Prop) (t : List A) :=
  ∃ q, t.foldl (advance B) s q ∧ B.final q

theorem finish_sub (B : Scan A Q) {s u : Q → Prop} (h : ∀ q, s q → u q) (t : List A) :
    finish B s t → finish B u t := by
  induction t generalizing s u with
  | nil => exact fun ⟨q,v,w⟩ => ⟨q,h q v,w⟩
  | cons a t ih =>
    exact ih (s := advance B s a) (u := advance B u a)
      (fun q ⟨r,v,w⟩ => ⟨r,h r v,w⟩)

def wordScan (J : Band) (B : Scan A Q) : Test J (Option A) (Q → Prop) where
  delta s z U := match z with
    | none => ∃ q, s q ∧ B.final q
    | some a => ∃ u, (∀ q, u q → advance B s a q) ∧ U (false,u,sink J false)
  mono _ z _ _ h := by
    cases z
    · exact id
    · exact fun ⟨u,w,v⟩ => ⟨u,w,h _ v⟩

theorem scan_accept (J : Band) (B : Scan A Q) (s : Q → Prop)
    (h : Pass b e l (finish B s) x) :
    Win (choiceGame b e l (wordScan J B)) true (x,s) := by
  generalize w : finish B s = P at h
  induction h generalizing s with
  | done d v =>
    rw [← w] at v
    apply (one_step (choice_bound _ _ _ _) _).mpr
    simp only [choiceGame,wordScan,d]
    exact v
  | @more P x a S d z _ ih =>
    apply (one_step (choice_bound _ _ _ _) _).mpr
    simp only [choiceGame,wordScan,d]
    subst P
    exact ⟨_,fun _ => id,realize_mono (fun y _ v => ih y v (advance B s a) rfl) z⟩

theorem scan_exact (J : Band) (B : Scan A Q) (s : Q → Prop) :
    Win (choiceGame b e l (wordScan J B)) true (x,s) ↔ Pass b e l (finish B s) x := by
  refine ⟨?_,scan_accept J B s⟩
  rintro ⟨F,start⟩
  by_contra bad
  let D := fun z : X × (Q → Prop) => F.dom z ∧ ¬ Pass b e l (finish B z.2) z.1
  let E := fun (z : Subtype D) k (w : Subtype D) =>
    k = color J (sink J false) ∧ F.edge z.val k w.val
  have step : ∀ z, ∃ k w, E z k w := by
    rintro ⟨⟨y,t⟩,v,n⟩
    have p := F.play _ v
    change (choiceGame b e l (wordScan J B)).step (y,t) _ at p
    cases h : l y with
    | none =>
      simp only [choiceGame,wordScan,h] at p
      exact False.elim (n (.done h p))
    | some a =>
      simp only [choiceGame,wordScan,h] at p
      obtain ⟨u,m,r⟩ := p
      by_contra no
      apply n
      refine Pass.more h r ?_
      intro w g
      apply pass_mono (P := finish B u) (finish_sub B m)
      exact Classical.byContradiction (fun j => no ⟨_,⟨(w,u),F.stay _ _ _ g,j⟩,rfl,g⟩)
  obtain ⟨p,c,_,path⟩ := chain E ⟨(x,s),start,bad⟩ step
  exact Bool.false_ne_true (good_unique (constant_good false (fun i => (path i).1))
    (F.parity (fun i => (p i).val) c (fun i => (path i).2)))

end SerialProof
end Index
