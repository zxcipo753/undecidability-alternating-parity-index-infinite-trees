module
public import Index.FrontGames
@[expose] public section
namespace Index
namespace Effective
open scoped Classical

variable {I X H C A : Type} [Primcodable X] {K : Band}

theorem fin_ex [Fintype C] {p : X → C → Prop} (h : ∀ c, PrimrecPred (fun x => p x c)) :
    PrimrecPred (fun x => ∃ c, p x c) := by
  have r : ∀ l : List C, PrimrecPred (fun x => ∃ c ∈ l, p x c) := by
    intro l
    induction l with
    | nil =>
      exact (Primrec.primrecPred (p := fun _ : X => False) (.const false)).of_eq (by simp)
    | cons c l ih =>
      exact ((h c).or ih).of_eq (fun x => by simp)
  exact (r Finset.univ.toList).of_eq (by simp)

theorem fin_all [Fintype C] {p : X → C → Prop} (h : ∀ c, PrimrecPred (fun x => p x c)) :
    PrimrecPred (fun x => ∀ c, p x c) :=
  (fin_ex (p := fun x c => ¬ p x c) (fun c => (h c).not)).not.of_eq (by simp)

variable (al : Listing A) (a : A) (cl : Listing C) (D : Front K A C H)
    (b : H → X → Graph → Bool)

abbrev Query (X : Type) := (X × Graph) × Stack × Cell

def frontBit (z : Query X) (w : Atom K (C ⊕ H)) : Bool :=
  let i := nextId z.1.2 z.2.2.1 w.1
  Sum.elim (fun c => (z.2.1[color K w.2.2]?.getD []).contains (i,letterId cl c))
    (fun j => b j z.1.1 (reroot z.1.2 i)) w.2.1

noncomputable def frontStep (u : X × Graph) (v : Stack) (x : Cell) :=
  decide (∃ c y, letterId cl c = x.2 ∧
    letterId al y = labelId (alphabet al) (letterId al a) u.2 x.1 ∧
    D.delta c y (fun w => frontBit cl b (u,v,x) w = true))

theorem frontBit_rec (hb : ∀ j, Primrec₂ (b j)) (w : Atom K (C ⊕ H)) :
    Primrec (fun z => frontBit cl b z w) := by
  rcases w with ⟨d,c|j,k⟩
  · simp only [frontBit,Sum.elim_inl,nextId]
    program
  · simp only [frontBit,Sum.elim_inr,reroot,nextId]
    exact (hb j).comp (by program) (by program)

theorem frontStep_rec [Fintype H] (hb : ∀ j, Primrec₂ (b j)) :
    Primrec (fun z : Query X => frontStep al a cl D b z.1 z.2.1 z.2.2) := by
  unfold frontStep
  apply PrimrecPred.decide
  let _ := enumerated al
  let _ := enumerated cl
  apply fin_ex
  intro c
  apply fin_ex
  intro y
  apply PrimrecPred.and (Primrec.eq.comp (.const _) (sndP (sndP .snd)))
  apply PrimrecPred.and
  · apply Primrec.eq.comp (.const _)
    unfold labelId
    program
  have known : ∀ (w : Atom K (C ⊕ H)), Primrec (fun z => frontBit cl b z w) :=
    frontBit_rec cl b hb
  let p := fun (z : Query X) (s : Atom K (C ⊕ H) → Bool) =>
    D.delta c y (fun w => s w = true) ∧ ∀ w, frontBit cl b z w = s w
  have pp : ∀ s, PrimrecPred (fun z => p z s) := by
    intro s
    apply PrimrecPred.and
    · apply Primrec.primrecPred; exact .const _
    · exact fin_all (fun w => Primrec.eq.comp (known w) (.const _))
  apply (fin_ex pp).of_eq
  intro z
  exact ⟨fun ⟨s,h,e⟩ => (funext e).symm ▸ h,fun h => ⟨_,h,fun _ => rfl⟩⟩

def positions (g : Graph) := cross (List.range (g.1+1)) (alphabet cl)

noncomputable def runFront (c : C) (x : X) (g : Graph) :=
  solve (positions cl g) (frontStep al a cl D b (x,g)) (K.lo+K.width)
    ((firstWorld g).val,letterId cl c)

theorem runFront_rec [Fintype H] (hb : ∀ j, Primrec₂ (b j)) (c : C) :
    Primrec₂ (runFront al a cl D b c) := by
  have hp : Primrec (fun z : X × Graph => positions cl z.2) := by
    unfold positions
    program
  have aux : Primrec (fun z : X × Graph => (z,(K.lo+K.width,([] : Stack)))) := by program
  unfold Primrec₂ runFront solve
  apply hasP
  · exact (answers_rec (b := frontStep al a cl D b) hp (frontStep_rec al a cl D b hb)).comp aux
  · exact Primrec.pair (Primrec.nat_mod.comp (fstP (sndP .snd))
      (Primrec.nat_add.comp (fstP .snd) (.const 1))) (.const _)

omit [Primcodable X] in
theorem runFront_exact (c : C) (x : X) (g : Graph) (L : H → Tree A → Prop)
    (e : ∀ j v, b j x v = true ↔ L j (unfoldGraph al a v)) :
    runFront al a cl D b c x g = true ↔ Win (frontGame al a D L g) true (firstWorld g,c) := by
  let m := fun y : World g × C => (y.1.val,letterId cl y.2)
  have mem : ∀ z, z ∈ positions cl g ↔ ∃ y, m y = z := by
    rintro ⟨i,k⟩
    simp only [positions,mem_cross,List.mem_range,alphabet,List.mem_map,cl.all,true_and]
    constructor
    · rintro ⟨t,u,rfl⟩; exact ⟨(⟨i,t⟩,u),rfl⟩
    · rintro ⟨⟨u,v⟩,p⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
      exact ⟨u.isLt,v,rfl⟩
  have inj : Function.Injective m := by
    rintro ⟨i,j⟩ ⟨k,t⟩ p
    exact Prod.ext (Fin.ext (Prod.mk.inj p).1) (letter_inj cl (Prod.mk.inj p).2)
  unfold runFront solve
  apply answers_correct mem inj (front_cap al a D L g) [] (x := (firstWorld g,c))
  rintro ⟨i,u⟩ w _
  simp only [frontStep,m,List.append_nil,decide_eq_true_eq,label_id,(letter_inj cl).eq_iff,
    (letter_inj al).eq_iff,exists_and_left,exists_eq_left,frontGame]
  apply iff_of_eq
  apply congrArg (D.delta u _)
  funext z
  rcases z with ⟨d,r|j,k⟩
  · rfl
  · exact propext (e j _)

def ReadsFamily (al : Listing A) (a : A) (ι : I → X) (L : I → Tree A → Prop) :=
  ∃ u : X → Graph → Bool, Primrec₂ u ∧ ∀ i g, u (ι i) g = true ↔ L i (unfoldGraph al a g)

theorem read_front (cl : Listing C) [Fintype H] {ι : I → X} {Q : I → Type} {L : I → H → Tree A → Prop}
    {B : ∀ i, Test K A (Q i)} {f : ∀ i, C → Q i} {j : ∀ i, H → Q i}
    (h : ∀ i, linked D (B i) (f i) (j i))
    (spec : ∀ i t u, Accept (B i) (j i t) u ↔ L i t u)
    (read : ∀ t, ReadsFamily al a ι (fun i => L i t)) (c : C) :
    ReadsFamily al a ι (fun i => Accept (B i) (f i c)) := by
  unfold ReadsFamily at read
  choose u p e using read
  refine ⟨_,runFront_rec al a cl D u p c,fun i g => ?_⟩
  exact (runFront_exact al a cl D u c (ι i) g (L i) (fun t v => e t i v)).trans
    (front_exact al a (h i) (spec i) g c).symm

end Effective
end Index
