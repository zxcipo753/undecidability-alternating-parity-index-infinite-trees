module
public import Index.InkFrames
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 1200000
variable {J : Band} {A V : Type}

-- A syntax tree number, pending references, validity of captured references,
-- and the result of the positive atom test.
abbrev Entry := ℕ × List (ℕ × ℕ) × Bool × Bool

def node (j a b : ℕ) := Effective.Uniform.code (j,a,b)
def leaf (i : ℕ) (b : Bool) : Entry := (node 0 i 0,[],true,b)
def ref (i : ℕ) : Entry := (node 1 i 0,[(i,0)],true,true)
def fork (j : ℕ) (p q : Entry) : Entry :=
  (node j p.1 q.1,p.2.1 ++ q.2.1,p.2.2.1 && q.2.2.1,p.2.2.2 && q.2.2.2)
def unary (j : ℕ) (p : Entry) : Entry := (node j p.1 0,p.2)
def capture (c : ℕ) (p : Entry) : Entry :=
  (node 6 c p.1, (p.2.1.filter (fun a => !(decide (a.1 = 0)))).map
      (fun a => (a.1-1,bif decide (a.2 ≤ c) then c else a.2)),
    p.2.2.1 && p.2.1.all (fun a => !(decide (a.1 = 0)) || decide (a.2 ≤ c)),p.2.2.2)

def names (e : V → ℕ) (x : Option V) : ℕ :=
  Option.casesOn x 0 (fun v => e v + 1)

variable (al : Listing A) (R : A → A → Prop)

noncomputable def literal (p : A → Bool) := leaf (letterId (listBits al) p) (decide (respects R p))
noncomputable def write : {V : Type} → (V → ℕ) → Mu J Unit A V → Entry
  | _, _, .atom p => literal al R p
  | _, e, .var v => ref (e v)
  | _, e, .conj p q => fork 2 (write e p) (write e q)
  | _, e, .disj p q => fork 3 (write e p) (write e q)
  | _, e, .dia _ p => unary 4 (write e p)
  | _, e, .box _ p => unary 5 (write e p)
  | _, e, .bind c p => capture c.val (write (names e) p)

theorem names_inj {e : V → ℕ} (i : Function.Injective e) : Function.Injective (names e) := by
  rintro (_|a) (_|b) <;> simp [names,i.eq_iff]

theorem write_inj (p : Mu J Unit A V) (e : V → ℕ) (i : Function.Injective e)
    (q : Mu J Unit A V) (h : (write al R e p).1 = (write al R e q).1) : p = q := by
  induction p with
  | atom f =>
    cases q <;> simp [write,literal,leaf,ref,fork,unary,capture,node,code_inj.eq_iff,
      (letter_inj (listBits al)).eq_iff] at h
    rw [h]
  | var v =>
    cases q <;> simp [write,literal,leaf,ref,fork,unary,capture,node,code_inj.eq_iff,i.eq_iff] at h
    rw [h]
  | conj p r ih jh | disj p r ih jh =>
    cases q <;> simp [write,literal,leaf,ref,fork,unary,capture,node,code_inj.eq_iff] at h
    rw [ih e i _ h.1,jh e i _ h.2]
  | dia d p ih | box d p ih =>
    cases q <;> simp [write,literal,leaf,ref,fork,unary,capture,node,code_inj.eq_iff] at h
    rw [ih e i _ h]
  | bind c p ih =>
    cases q <;> simp [write,literal,leaf,ref,fork,unary,capture,node,code_inj.eq_iff] at h
    rw [Fin.ext h.1,ih _ (names_inj i) _ h.2]

theorem positive (p : Mu J Unit A V) (e : V → ℕ) :
    (write al R e p).2.2.2 = true ↔ p.positive R := by
  induction p <;> simp_all [write,literal,leaf,ref,fork,unary,capture,Mu.positive]

def covers (e : V → ℕ) (s : Entry) :=
  ∀ a ∈ s.2.1, ∃ v, e v = a.1

theorem covers_bind (e : V → ℕ) (s : Entry) (c : ℕ) :
    covers e (capture c s) ↔ covers (names e) s := by
  constructor
  · intro h a l
    by_cases z : a.1 = 0
    · exact ⟨none,z.symm⟩
    obtain ⟨v,t⟩ := h _ (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨l,by simp [z]⟩,rfl⟩)
    exact ⟨some v,by change e v = a.1 - 1 at t; simp [names,t]; omega⟩
  · intro h a l
    obtain ⟨b,g,rfl⟩ := List.mem_map.mp l
    obtain ⟨m,k⟩ := List.mem_filter.mp g
    obtain ⟨_|v,r⟩ := h b m
    · simp [← r,names] at k
    · exact ⟨v,by simp [← r,names]⟩

theorem covers_fork (e : V → ℕ) (s t : Entry) (j : ℕ) :
    covers e (fork j s t) ↔ covers e s ∧ covers e t := by
  simp only [covers,fork,List.forall_mem_append]

theorem covers_write (p : Mu J Unit A V) (e : V → ℕ) : covers e (write al R e p) := by
  induction p with
  | atom => simp [covers,write,literal,leaf]
  | var v => exact fun _ h => by simp [write,ref] at h; subst_vars; exact ⟨v,rfl⟩
  | conj p q i j | disj p q i j => rw [write,covers_fork]; exact ⟨i e,j e⟩
  | dia _ p i | box _ p i => rw [write]; exact i e
  | bind _ p i => rw [write,covers_bind]; exact i _

theorem capture_ref (s : Entry) (c i j : ℕ) :
    (i,j) ∈ (capture c s).2.1 ↔ ∃ k, (i+1,k) ∈ s.2.1 ∧ j = max c k := by
  simp only [capture,List.mem_map,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,
    Prod.exists,Prod.mk.injEq,Bool.cond_eq_ite,decide_eq_true_eq]
  constructor
  · rintro ⟨a,b,⟨h,z⟩,rfl,rfl⟩
    refine ⟨b,by rwa [show a-1+1=a by omega],?_⟩
    split <;> omega
  · rintro ⟨k,h,rfl⟩
    exact ⟨i+1,k,⟨h,by omega⟩,rfl,by split <;> omega⟩

theorem free (p : Mu J Unit A V) (e : V → ℕ) (i : Function.Injective e) (v : V) :
    p.free v ↔ ∃ k, (e v,k) ∈ (write al R e p).2.1 := by
  induction p with
  | atom => simp [write,literal,leaf,Mu.free]
  | var => simp [write,ref,Mu.free,i.eq_iff,eq_comm]
  | conj p q h g | disj p q h g =>
    simp only [write,fork,List.mem_append,Mu.free,h e i,g e i,exists_or]
  | dia _ p h | box _ p h => exact h e i v
  | bind c p h =>
    simp only [write,Mu.free,h _ (names_inj i),names,capture_ref]
    exact ⟨fun ⟨k,t⟩ => ⟨_,k,t,rfl⟩,fun ⟨_,k,t,_⟩ => ⟨k,t⟩⟩


def fits (e : V → ℕ) (r : V → Color J) (s : Entry) :=
  s.2.2.1 = true ∧ ∀ v k, (e v,k) ∈ s.2.1 → k ≤ (r v).val

theorem fits_fork (e : V → ℕ) (r : V → Color J) (s t : Entry) (j : ℕ) :
    fits e r (fork j s t) ↔ fits e r s ∧ fits e r t := by
  simp only [fits,fork,Bool.and_eq_true,List.mem_append]
  exact ⟨fun ⟨⟨a,b⟩,h⟩ => ⟨⟨a,fun v k t => h v k (.inl t)⟩,b,fun v k t => h v k (.inr t)⟩,
    fun ⟨⟨a,h⟩,b,g⟩ => ⟨⟨a,b⟩,fun v k => Or.rec (h v k) (g v k)⟩⟩

theorem fits_capture (e : V → ℕ) (r : V → Color J) (c : Color J) (s : Entry) :
    fits e r (capture c.val s) ↔
      (∀ v, (∃ k, (e v+1,k) ∈ s.2.1) → c ≤ r v) ∧ fits (names e) (extendEnv r c) s := by
  constructor
  · rintro ⟨b,h⟩
    have u (v : V) (k) (t : (e v+1,k) ∈ s.2.1) : max c.val k ≤ (r v).val :=
      h v _ ((capture_ref _ _ _ _).mpr ⟨k,t,rfl⟩)
    obtain ⟨a,l⟩ := Bool.and_eq_true _ _ |>.mp b
    refine ⟨fun v ⟨k,t⟩ => (max_le_iff.mp (u v _ t)).1,a,?_⟩
    rintro (_|v) k t
    · have d := List.all_eq_true.mp l (0,k) t
      change k ≤ c.val
      simpa using d
    · exact (max_le_iff.mp (u v _ t)).2
  · rintro ⟨h,b,l⟩
    constructor
    · apply (Bool.and_eq_true _ _).mpr
      refine ⟨b,List.all_eq_true.mpr ?_⟩
      rintro ⟨i,k⟩ t
      by_cases z : i = 0
      · subst i
        have d : k ≤ c.val := l none k t
        simp [d]
      · simp [z]
    · intro v k t
      obtain ⟨m,u,rfl⟩ := (capture_ref _ _ _ _).mp t
      exact max_le (h v ⟨m,u⟩) (l (some v) m u)

theorem ranked (p : Mu J Unit A V) (e : V → ℕ) (i : Function.Injective e) (r : V → Color J) :
    p.ranked r ↔ fits e r (write al R e p) := by
  induction p with
  | atom => simp [write,literal,leaf,Mu.ranked,fits]
  | var v =>
    simp only [write,ref,Mu.ranked,fits,List.mem_singleton,Prod.mk.injEq]
    exact ⟨fun _ => ⟨trivial,by rintro _ _ ⟨_,rfl⟩; exact Nat.zero_le _⟩,fun _ => trivial⟩
  | conj p q h g | disj p q h g =>
    rw [write,fits_fork,Mu.ranked,h e i,g e i]
  | dia _ p h | box _ p h => exact h e i r
  | bind c p h =>
    rw [write,fits_capture,Mu.ranked,h _ (names_inj i)]
    simp only [free al R p _ (names_inj i),names]

end SyntaxCode
end Index
