module
public import Index.Exits
@[expose] public section
namespace Index
open scoped Classical
variable {A Q V : Type} {J : Band}

noncomputable def addPort (a : Port J Q) (names : Port J Q → Option V) (z : Port J Q) :
    Option (Option V) := if z = a then some none else (names z).map some

theorem port_mask (B : Test J A Q) (S : Finset (Port J Q)) (a : Port J Q) (m : a ∈ S)
    (names : Port J Q → Option V) (t : Tree A) (e : Env V) (U : Nodes) :
    active B t (S.erase a) (addPort a names) (extendEnv e U) =
    mask (active B t S names e) (color J a.1) a.2 U := by
  unfold active mask
  congr 1
  funext x P
  apply congrArg
  funext z
  have eq : (color J z.2.2 = color J a.1 ∧ z.2.1 = a.2) ↔ (z.2.2,z.2.1) = a := by
    simp [color,Prod.ext_iff,Fin.val_inj]
  simp only [addPort,Finset.mem_erase,exits,eq]
  by_cases k : (z.2.2,z.2.1) = a
  · simp [k,m,readName,extendEnv]
  · have un : ∀ v : Option V, readName (extendEnv e U) (v.map some) = readName e v := by
      intro v; cases v <;> rfl
    simp [k,un]

def plug (x : Modal J A V) : Option V → Modal J A V
  | none => x
  | some v => .ref v

theorem modal_reduce (B : Test J A Q) (S : Finset (Port J Q)) (a : Port J Q) (m : a ∈ S)
    (hi : ∀ z ∈ S, z.1 ≤ a.1) (r : V → Color J) (names : Port J Q → Option V)
    (bound : ∀ v, a.1 ≤ r v) (F : Q → Modal J A (Option V))
    (num : ∀ q, numbered (extendEnv r a.1) (F q))
    (sem : ∀ q t e u, meaning t (F q) e u ↔
      Win (active B t (S.erase a) (addPort a names) e) true (u,q)) :
    let H := fun q => replaceVar (plug (Modal.bind a.1 (F a.2))) (F q)
    (∀ q, numbered r (H q)) ∧
      ∀ q t e u, meaning t (H q) e u ↔ Win (active B t S names e) true (u,q) := by
  let x := Modal.bind a.1 (F a.2)
  have nx : numbered r x := ⟨fun v _ => bound v,num _⟩
  refine ⟨?_,?_⟩
  · intro q
    apply replace_numbered _ _ _ _ (num q)
    · rintro (_|v)
      · exact nx
      · trivial
    · rintro (_|v) w h
      · exact bound _
      · change v = w at h
        subst w
        exact le_rfl
  · intro q t e u
    have cap : Bounded (active B t S names e) (color J a.1+1) := by
      apply active_bound
      intro z p
      exact Nat.lt_succ_of_le (Nat.add_le_add_left (hi z p) _)
    obtain ⟨fixedEq,solution⟩ := scalar_exact cap a.2
    let w := fun v => Win (active B t S names e) true (v,a.2)
    have be : bindBody (meaning t (F a.2)) e =
        returnMap (active B t S names e) (color J a.1) a.2 := by
      apply OrderHom.ext
      funext U v
      change meaning t (F a.2) (extendEnv e U) v = _
      rw [propext (sem _ _ _ _),port_mask B S a m names t e U]
      rfl
    have xe : meaning t x e = w := by
      change fixed (EvenP (color J a.1)) (bindBody (meaning t (F a.2)) e) = _
      rw [be]
      exact fixedEq.symm
    have pe : (fun i => meaning t (plug x i) e) = extendEnv e w := by
      funext i
      cases i
      · exact xe
      · rfl
    rw [replace_meaning,pe,sem,port_mask B S a m names t e w]
    exact solution _

theorem largest_port (S : Finset (Port J Q)) (h : S.Nonempty) :
    ∃ a ∈ S, ∀ z ∈ S, z.1 ≤ a.1 := by
  induction S using Finset.induction_on with
  | empty => simp at h
  | @insert a S _ ih =>
    rcases S.eq_empty_or_nonempty with e|p
    · subst S; simp
    obtain ⟨u,m,k⟩ := ih p
    rcases le_total a.1 u.1 with l|l
    · refine ⟨u,Finset.mem_insert_of_mem m,?_⟩
      intro z w
      rcases Finset.mem_insert.mp w with rfl|b
      · exact l
      · exact k _ b
    · refine ⟨a,Finset.mem_insert_self _ _,?_⟩
      intro z w
      rcases Finset.mem_insert.mp w with rfl|b
      · exact le_rfl
      · exact (k _ b).trans l

theorem build_formulas [Fintype Q] [Fintype A] (B : Test J A Q)
    (S : Finset (Port J Q)) (r : V → Color J) (names : Port J Q → Option V)
    (bound : ∀ z ∈ S, ∀ v, z.1 ≤ r v) :
    ∃ H : Q → Modal J A V, (∀ q, numbered r (H q)) ∧
      ∀ q t e u, meaning t (H q) e u ↔ Win (active B t S names e) true (u,q) := by
  induction S using Finset.strongInductionOn generalizing V with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      exact ⟨stepFormula B names,step_numbered B names r,step_meaning B names⟩
    obtain ⟨a,m,hi⟩ := largest_port S h
    have l : ∀ z ∈ S.erase a, ∀ v, z.1 ≤ extendEnv r a.1 v := by
      intro z p v
      have k := (Finset.mem_erase.mp p).2
      cases v
      · exact hi z k
      · exact bound z k _
    obtain ⟨F,n,e⟩ := ih (S.erase a) (Finset.erase_ssubset m) (extendEnv r a.1)
      (addPort a names) l
    exact ⟨fun q => replaceVar (plug (Modal.bind a.1 (F a.2))) (F q),
      modal_reduce B S a m hi r names (bound a m) F n e⟩

theorem to_modal [Fintype A] {L : Tree A → Prop} (h : Recognizes J L) :
    ClosedLanguage J L := by
  obtain ⟨Q,fin,B,q,m⟩ := h
  let names : Port J Q → Option Empty := fun _ => none
  obtain ⟨F,n,e⟩ := build_formulas B Finset.univ Empty.elim names (fun _ _ v => v.elim)
  refine ⟨F q,n q,fun t => (e q t Empty.elim []).trans ?_⟩
  have eq : active B t Finset.univ names Empty.elim = run B t := by
    unfold active run
    congr 1
    funext x P
    simp
  rw [eq]
  exact m t

end Index
