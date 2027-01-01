module
public import Index.Visible
@[expose] public section
namespace Index
open scoped Classical
variable {J : Band} {A Q I : Type}

def OrderedTest (R : A → A → Prop) (B : Test J A Q) :=
  ∀ q a b, R a b → ∀ P, B.delta q a P → B.delta q b P

def OrderedLanguage (R : A → A → Prop) (J : Band) (L : Tree A → Prop) :=
  ∃ (S : Type) (_ : Fintype S) (B : Test J A S) (q : S), OrderedTest R B ∧
    ∀ t, Accept B q t ↔ L t

def bitStep (x y : A × Bool) := x.1 = y.1 ∧ x.2 = false ∧ y.2 = true
def letterStep (x y : Bool) := x = false ∧ y = true

theorem bit_order {L : Tree (A × Bool) → Prop} :
    OrderedLanguage bitStep J L ↔ PositiveBitLanguage J L := by
  constructor
  · rintro ⟨S,f,B,q,m,h⟩
    exact ⟨S,f,B,q,fun r a => m r (a,false) (a,true) ⟨rfl,rfl,rfl⟩,h⟩
  · rintro ⟨S,f,B,q,m,h⟩
    refine ⟨S,f,B,q,?_,h⟩
    rintro r ⟨a,b⟩ ⟨c,d⟩ ⟨e,g,k⟩
    change a = c at e
    change b = false at g
    change d = true at k
    subst c b d
    exact m r a

theorem letter_order {L : Tree Bool → Prop} :
    OrderedLanguage letterStep J L ↔ PositiveLetter J L := by
  constructor
  · rintro ⟨S,f,B,q,m,h⟩
    exact ⟨S,f,B,q,fun r => m r false true ⟨rfl,rfl⟩,h⟩
  · rintro ⟨S,f,B,q,m,h⟩
    exact ⟨S,f,B,q,fun r a b e => by rw [e.1,e.2]; exact m r,h⟩

variable {R : A → A → Prop} {L N : Tree A → Prop}

theorem ordered_iff (h : OrderedLanguage R J L) (e : ∀ t, L t ↔ N t) : OrderedLanguage R J N :=
  (funext (fun t => propext (e t)) : L = N) ▸ h

theorem ordered_combine [Fintype I] {K : I → Tree A → Prop}
    (h : ∀ i, OrderedLanguage R J (K i)) (F : Positive I) :
    OrderedLanguage R J (fun t => F.fn (fun i => K i t)) := by
  unfold OrderedLanguage at h
  choose S f B q m e using h
  let H : Positive (Sigma S) := ⟨fun P => F.fn (fun i => P ⟨i,q i⟩),
    fun _ _ l => F.mono _ _ (fun _ => l _)⟩
  refine ⟨_,inferInstance,combine B H,none,?_,fun t => ?_⟩
  · rintro (_|z) a b r P
    · exact H.mono _ _ (fun z => m z.1 z.2 a b r _)
    · exact m z.1 z.2 a b r _
  · rw [combine_exact]
    change F.fn (fun i => Accept (B i) (q i) t) ↔ _
    simp only [e]

theorem ordered_pair (h : OrderedLanguage R J L) (g : OrderedLanguage R J N) (F : Positive Bool) :
    OrderedLanguage R J (fun t => F.fn (fun i => if i then N t else L t)) := by
  apply ordered_combine (K := fun i t => if i then N t else L t) _ F
  intro i
  cases i
  · exact h
  · exact g

theorem ordered_and (h : OrderedLanguage R J L) (g : OrderedLanguage R J N) :
    OrderedLanguage R J (fun t => L t ∧ N t) :=
  ordered_pair h g ⟨fun p => p false ∧ p true,fun _ _ m a => ⟨m _ a.1,m _ a.2⟩⟩

theorem ordered_or (h : OrderedLanguage R J L) (g : OrderedLanguage R J N) :
    OrderedLanguage R J (fun t => L t ∨ N t) :=
  ordered_pair h g ⟨fun p => p false ∨ p true,fun _ _ m => Or.imp (m _) (m _)⟩

theorem ordered_address (R : A → A → Prop) (J : Band) (P : A → Prop)
    (m : ∀ a b, R a b → P a → P b) (u : Addr) :
    OrderedLanguage R J (fun t => P (t u)) := by
  induction u using List.reverseRecOn with
  | nil =>
    exact ⟨_,inferInstance,letter_test J P,(),fun _ a b r _ => m a b r,
      fun t => one_step (run_bound (letter_test J P) t) ([],())⟩
  | append_singleton u d ih =>
    obtain ⟨S,f,B,q,p,e⟩ := ih
    refine ⟨_,inferInstance,nextTest B q d,none,?_,fun t => ?_⟩
    · rintro (_|r) a b h P
      · exact id
      · exact p r a b h _
    · unfold Accept
      rw [one_step (run_bound _ _)]
      change Win (run (nextTest B q d) t) true ([d],some q) ↔ _
      rw [subtree_exact]
      exact (embed (run_bound B (subtree t [d])) (fun z => (z.1,some z.2))
        (by rintro ⟨v,r⟩ ⟨w,s⟩; simp) (fun _ _ => Iff.rfl) ([],q)).trans (e _)

variable [Fintype I] {K : I → Tree A → Prop}

theorem ordered_queries [Fintype Q] (B : Test J (Signals A I) Q) (q : Q)
    (mono : MonotoneInput B)
    (m : ∀ r a b, R a b → ∀ p P, B.delta r (a,p) P → B.delta r (b,p) P)
    (ok : ∀ i, OrderedLanguage R J (K i)) :
    OrderedLanguage R J (fun t => Accept B q (sample K t)) := by
  unfold OrderedLanguage at ok
  choose S f C z h w using ok
  refine ⟨_,inferInstance,expand B C z,.inl q,?_,fun t => ⟨?_,?_⟩⟩
  · rintro (r|v|v) a b e P
    · exact fun ⟨p,u,j⟩ => ⟨p,u,m r a b e p _ j⟩
    · exact id
    · exact h v.1 v.2 a b e _
  · intro p
    exact (determined (run_bound B (sample K t)) ([],q)).resolve_right
      (expand_excludes (b := true) mono w p)
  · intro e
    exact (determined (run_bound (expand B C z) t) ([],.inl q)).resolve_right
      (fun p => expand_excludes (b := false) mono w p e)

theorem ordered_all (ok : ∀ i, OrderedLanguage R J (K i))
    (P : (I → Prop) → Prop) (m : ∀ x y, (∀ i, x i → y i) → P x → P y) :
    OrderedLanguage R J (fun t => ∀ u, P (sample K t u).2) := by
  let p := fun z : Signals A I => P z.2
  exact ordered_iff (ordered_queries (everywhere J p) ()
    (fun _ _ x y _ l a => ⟨m x y l a.1,a.2⟩) (fun _ _ _ _ _ _ => id) ok)
    (fun t => all_exact J p (sample K t))

theorem ordered_some (ok : ∀ i, OrderedLanguage R J (K i))
    (P : (I → Prop) → Prop) (m : ∀ x y, (∀ i, x i → y i) → P x → P y) :
    OrderedLanguage R J (fun t => ∃ u, P (sample K t u).2) := by
  let p := fun z : Signals A I => P z.2
  exact ordered_iff (ordered_queries (somewhere J p) ()
    (fun _ _ x y _ l => Or.imp (m x y l) id) (fun _ _ _ _ _ _ => id) ok)
    (fun t => some_exact J p (sample K t))

end Index
