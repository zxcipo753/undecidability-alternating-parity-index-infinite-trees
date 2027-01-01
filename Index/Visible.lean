module
public import Index.BitSubstitution
@[expose] public section
namespace Index
open scoped Classical
open Mark
variable {A D I : Type} {J : Band} {U : Tree A → Prop} {V : Bool → Tree A → Prop}

theorem extend_answers (C : Certificates A D V) {s t : Side A D} (m : Extends s t) :
    (decode U C s ≠ .bottom → decode U C t ≠ .bottom) ∧
    (decode U C s = .top → decode U C t = .top) ∧
    (∀ i j, decode U C s = .letter i → decode U C t = .letter j → Raises i j) := by
  have cl : Clash s → Clash t := by
    rintro (⟨u,a,b,h,g,n⟩|⟨i,u,a,b,h,g,n⟩)
    · exact Or.inl ⟨u,a,b,m.1 _ _ h,m.1 _ _ g,n⟩
    · exact Or.inr ⟨i,u,a,b,m.2 _ _ _ h,m.2 _ _ _ g,n⟩
  have base : BaseOK U s → BaseOK U t :=
    fun ⟨x,h,g⟩ => ⟨x,fun u => m.1 _ _ (h u),g⟩
  have cert : CertOK C s → CertOK C t := by
    intro h i
    obtain ⟨x,f,p⟩ := h i
    exact ⟨x,fun u => m.2 _ _ _ (f u),p⟩
  have ne : ∀ i, Mismatch C s i → Mismatch C t i :=
    fun i ⟨u,a,b,l,r,n⟩ => ⟨u,a,b,m.1 _ _ l,m.2 _ _ _ r,n⟩
  constructor
  · rw [(exceptions U C s).1,(exceptions U C t).1]
    exact Or.imp cl (Or.imp base cert)
  constructor
  · rw [(exceptions U C s).2,(exceptions U C t).2]
    exact Or.imp cl (fun ⟨a,b,c,d⟩ => ⟨base a,cert b,ne _ c,ne _ d⟩)
  intro i j l r
  have nt : ¬ Clash t := fun a => by simp [decode,a] at r
  have ns : ¬ Clash s := mt cl nt
  have same : BaseOK U s → CertOK C s → s = t := by
    rintro ⟨x,h,_⟩ c
    have eq : ∀ {Z : Type} {p q : Bits Z} {y : Tree Z}, Full p y → ¬ Collision q →
        (∀ u a, p u a → q u a) → p = q := by
      intro Z p q y f clean inc
      funext u a
      apply propext
      refine ⟨inc u a,fun k => ?_⟩
      have e := (unique_track clean (x := y) (fun v => inc v _ (f v)) u a).mp k
      exact e.symm ▸ f u
    have p := eq h (fun a => nt (Or.inl a)) m.1
    have q : s.certBits = t.certBits := by
      funext b
      obtain ⟨_,z,_⟩ := c b
      exact eq z (fun a => nt (Or.inr ⟨b,a⟩)) (m.2 b)
    cases s; cases t; congr
  by_cases d : BaseOK U s
  · by_cases c : CertOK C s
    · rw [same d c,r] at l
      exact Or.inl (Value.letter.inj l.symm)
    simp only [decode,ns,d,c,ite_true,ite_false,Value.letter.injEq] at l
    subst i
    cases j with
    | free => exact Or.inl rfl
    | stop => simp [decode,nt,base d] at r; split_ifs at r <;> contradiction
    | force k => exact Or.inr ⟨.inl rfl,k,rfl⟩
  · by_cases c : CertOK C s
    · simp only [decode,ns,d,c,ite_true,ite_false,Value.letter.injEq] at l
      subst i
      cases j with
      | stop => exact Or.inl rfl
      | free => simp [decode,nt,cert c] at r; split_ifs at r <;> contradiction
      | force k => exact Or.inr ⟨.inr rfl,k,rfl⟩
    · simp [decode,ns,d,c] at l

def exposedGame (g : Board (up J)) (v : Tree Value) :=
  (∀ u, (g u).1 = false → v u ≠ .bottom) ∧
    ((∃ u, (g u).1 = false ∧ v u = .top) ∨ F g (fun u => ordinary (v u)))

theorem game_increasing (C : Certificates A D V) {s t : Tree (Side A D)}
    (m : ∀ u, Extends (s u) (t u)) (g : Board (up J)) :
    exposedGame g (decode U C ∘ s) → exposedGame g (decode U C ∘ t) := by
  have a := fun u => extend_answers (U := U) C (m u)
  rintro ⟨ok,p⟩
  have good := fun u h => (a u).1 (ok u h)
  refine ⟨good,?_⟩
  apply or_iff_not_imp_left.mpr
  intro no
  have notop : ∀ u, (g u).1 = false → decode U C (t u) ≠ .top :=
    fun u h e => no ⟨u,h,e⟩
  refine raises_game ?_ (p.resolve_left (fun ⟨u,h,e⟩ => notop u h ((a u).2.1 e)))
  intro u h
  have ordinary_eq : ∀ v : Value, v ≠ .bottom → v ≠ .top → v = .letter (ordinary v) := by
    rintro (_|_|_) <;> simp [ordinary]
  exact (a u).2.2 _ _ (ordinary_eq _ (ok u h) (mt (a u).2.1 (notop u h)))
    (ordinary_eq _ (good u h) (notop u h))

noncomputable def probePath (i : I) : List I → Addr
  | [] => []
  | j::l => if i = j then [false] else probePath i l ++ [true]

theorem at_probe (i : I) (l : List I) (t : Board J) :
    subtree t (probePath i l) = probe i l t := by
  induction l generalizing t with
  | nil => funext w; simp [probePath,subtree,probe]
  | cons j l ih =>
    by_cases e : i = j
    · simp [probePath,probe,e]
    · simp only [probePath,probe,ite_eq_right e,← ih,descend_twice]

variable [Fintype A] [Fintype D]

noncomputable def queryPath (u v : Addr) (i : Bit A D) :=
  probePath i Finset.univ.toList ++ (true::slot v) ++ (true::slot u)

noncomputable def querySide (A D : Type) [Fintype A] [Fintype D] (p : Tree Bool) (u : Addr) :
    Side A D :=
  ⟨fun v a => p (queryPath (D := D) u v (.inl a)),
   fun i v d => p (queryPath (A := A) u v (.inr (i,d)))⟩

noncomputable def exposed (U : Tree A → Prop) (C : Certificates A D V)
    (x : Tree (Letter J × Bool)) :=
  exposedGame (skeleton (Prod.fst ∘ x)) (decode U C ∘ querySide A D (Prod.snd ∘ x))

theorem exposed_increasing (C : Certificates A D V) :
    BitIncreasing (exposed (J := J) U C) := by
  intro x p q h
  exact game_increasing (U := U) C
    (s := querySide A D p) (t := querySide A D q)
    (fun _ => ⟨fun _ _ => h _,fun _ _ _ => h _⟩) (skeleton x)

theorem visible_answer (C : Certificates A D V) (t : Board J) :
    exposed U C (visible W t) ↔ total (decoder U C) t := by
  let p := Prod.snd ∘ visible (A := Letter J) W t
  have eq : ∀ u v (i : Bit A D), p (queryPath u v i) = true ↔
      bitAt (subtree t (true::slot u)) v i := by
    intro u v i
    change decide (W (subtree t (queryPath u v i))) = true ↔ _
    rw [decide_eq_true_eq,bitAt,← at_probe,descend_twice,descend_twice]
    simp only [queryPath,List.append_assoc]
  have same : querySide A D p = fun u => unpack A D (subtree t (true::slot u)) := by
    funext u
    unfold querySide unpack
    congr 1
    · funext v a; exact propext (eq u v (.inl a))
    · funext i v d; exact propext (eq u v (.inr (i,d)))
  change exposedGame (skeleton t) (decode U C ∘ querySide A D p) ↔ _
  rw [same]
  rfl

theorem exposed_lower (C : Certificates A D V) (test : Recognizes J U)
    (sub : ∀ i x, V i x → U x) (dis : ∀ x, V false x → ¬ V true x)
    (h : PositiveLetter J (codedBit (exposed (J := J) U C))) : Feasible J U V := by
  have r := substitute_positive (positive_pullback h) (game_test J)
  exact extract_cover C sub dis test (iff_language r (visible_answer C))

theorem positive_machine_lower {Q G : Type} [Fintype Q] [Fintype G] (width : 3 ≤ J.width)
    (M : MachineRule Q G) (C : Certificates (Letter J) D (forcedTerms M (tags J))) :
    let H := codedBit (exposed (J := J) (prescribed J M) C)
    (∀ s t, (∀ u, s u = true → t u = true) → H s → H t) ∧ (PositiveLetter J H → Halts M) :=
  ⟨coded_increasing (exposed_increasing C),
    fun h => (prescribed_iff width M).mp (exposed_lower C (prescribed_test width M)
      (forced_sub J M) (forced_disjoint J M) h)⟩

end Index
