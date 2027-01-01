module
public import Index.FrontPrograms
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {J K : Band} {Q I X : Type} [Primcodable X] {ι : I → X}
    {al : Listing (Letter J)} {a : Letter J}

abbrev GrammarCore := Bool ⊕ Bool

def grammarIn : GrammarCore → GrammarState Q
  | .inl b => .inl b
  | .inr b => .inr (.inl b)

def grammarPort : GrammarState Unit → GrammarCore ⊕ Unit
  | .inl b => .inl (.inl b)
  | .inr (.inl b) => .inl (.inr b)
  | .inr (.inr u) => .inr u

def syntaxFront (J : Band) (r : Pair K true) :
    Front K (Letter J) GrammarCore Unit :=
  let T := grammar r (letter_test K (fun _ : Letter J => True)) ()
  ⟨fun c x P => T.delta (grammarIn c) x (fun z => P (z.1,grammarPort z.2.1,z.2.2)),
    fun _ _ _ _ h => T.mono _ _ _ _ (fun _ => h _)⟩

theorem syntax_link (r : Pair K true) (B : Test K (Letter J) Q) (q : Q) :
    linked (syntaxFront J r) (grammar r B q) grammarIn (fun _ => .inr (.inr q)) := by
  rintro ((_ | _) | (_ | _)) x P <;> exact Iff.rfl

theorem forms_observed {L : I → Board J → Prop} (w : 3 ≤ K.width)
    (x : ∀ i, FixedTable K (L i)) (h : Observed al a ι (fun i => forgetBand (x i))) :
    Observed al a ι (fun i => forgetBand (formsCode w (x i))) := by
  constructor
  · have p : Primrec (fun u : Shape => (2+(2+u.1),u.2)) := by program
    obtain ⟨f,c,e⟩ := known_map h.1 p
    refine ⟨f,c,fun i => ?_⟩
    rw [e]
    let _ := enumerated (x i).states
    change (2+(2+count (x i).states),K.lo,K.width) =
      (count (listSum listBool (listSum listBool (x i).states)),K.lo,K.width)
    simp only [count_eq,Fintype.card_sum,Fintype.card_bool]
  · let r := evenPair K w
    have link := fun i => syntax_link r (x i).test (x i).start
    have spec := fun i (_ : Unit) t =>
      (grammar_leaf r (x i).test (x i).start t).trans ((x i).spec t)
    obtain ⟨b,c,e⟩ := read_front al a (syntaxFront J r) (listSum listBool listBool)
      (ι := ι) (L := fun i _ => L i) link spec (fun _ => h.2) (.inl false)
    exact ⟨b,c,fun i g => (e i g).trans ((formsCode w (x i)).spec _)⟩

abbrev GameNode := Sigma (fun _ : Bool × Bool => Unit)
abbrev EvalCore := Bool ⊕ (GameNode ⊕ (Bool × GameNode))

def evalIn {S : Bool → Type} : EvalCore → EvalState S (fun _ => Unit)
  | .inl b => .inl b
  | .inr u => .inr (.inr u)

def evalPort : EvalState (fun _ => Unit) (fun _ => Unit) → EvalCore ⊕ Bool
  | .inl b => .inl (.inl b)
  | .inr (.inl s) => .inr s.1
  | .inr (.inr u) => .inl (.inr u)

def semanticsFront (J : Band) : Front (room J) (Letter J) EvalCore Bool :=
  let T := evalTest (fun _ => letter_test (room J) (fun _ : Letter J => True))
    (fun _ => ()) (unitTest J) (fun _ => ())
  ⟨fun c x P => T.delta (evalIn c) x (fun z => P (z.1,evalPort z.2.1,z.2.2)),
    fun _ _ _ _ h => T.mono _ _ _ _ (fun _ => h _)⟩

variable {S : Bool → Type}

theorem semantics_link (B : ∀ b, Test (room J) (Letter J) (S b)) (p : ∀ b, S b) :
    linked (semanticsFront J) (evalTest B p (unitTest J) (fun _ => ())) evalIn
      (fun b => .inr (.inl ⟨b,p b⟩)) := by
  rintro (b | z) x P
  · exact Iff.rfl
  · cases z <;> exact Iff.rfl

theorem semantics_leaf (B : ∀ b, Test (room J) (Letter J) (S b)) (p : ∀ b, S b)
    (b : Bool) (t : Board J) :
    Accept (evalTest B p (unitTest J) (fun _ => ())) (.inr (.inl ⟨b,p b⟩)) t ↔
      Accept (B b) (p b) t :=
  embed (H := run (evalTest B p (unitTest J) (fun _ => ())) t) (run_bound (B b) t)
    (fun z => (z.1,.inr (.inl ⟨b,z.2⟩))) (by rintro ⟨u,v⟩ ⟨w,y⟩; simp)
    (fun _ _ => Iff.rfl) ([],p b)

def evaluator {L : Bool → Board J → Prop} (x : ∀ b, FixedTable (room J) (L b)) (s : Bool) :=
  present (evalListing (fun b => (x b).states))
    (evalTable (fun b => (x b).table) (fun b => (x b).start)) (.inl s)

theorem eval_size {L : Bool → Board J → Prop} (x : ∀ b, FixedTable (room J) (L b)) (s : Bool) :
    count (evaluator x s).states =
      2 + (count (x false).states + count (x true).states +
        (Fintype.card GameNode + 2 * Fintype.card GameNode)) := by
  let _ := fun b => enumerated (x b).states
  let S := fun b => (x b).State
  let _ : ∀ b, Fintype (S b) := fun b => enumerated (x b).states
  let e : Sigma S ≃ (S false ⊕ S true) :=
    ⟨fun z => match z with
      | ⟨false,q⟩ => .inl q
      | ⟨true,q⟩ => .inr q,
      Sum.elim (Sigma.mk false) (Sigma.mk true),
      by rintro ⟨_|_,q⟩ <;> rfl,by rintro (q|q) <;> rfl⟩
  have t : Fintype.card (Sigma S) = Fintype.card (S false) + Fintype.card (S true) :=
    (Fintype.card_congr e).trans Fintype.card_sum
  change count (evalListing (X := S) (fun b => (x b).states)) = _
  simp only [evalListing,count_eq,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,t]
  rfl

theorem evaluator_observed {L : I → Bool → Board J → Prop}
    (x : ∀ i b, FixedTable (room J) (L i b))
    (h : ∀ b, Observed al a ι (fun i => forgetBand (x i b))) (s : Bool) :
    Observed al a ι (fun i => evaluator (x i) s) := by
  classical
  constructor
  · let m := Fintype.card GameNode
    have p : Primrec (fun u : Shape × Shape =>
        (2+(u.1.1 + u.2.1 + (m + 2*m)),u.1.2)) := by program
    obtain ⟨f,c,e⟩ := known_map (known_pair (h false).1 (h true).1) p
    exact ⟨f,c,fun i => by rw [e]; dsimp only [sizeOfTest]; rw [eval_size]; rfl⟩
  · let cl : Listing EvalCore := ⟨Finset.univ.toList,by simp,inferInstance⟩
    let B := fun i b => (x i b).test
    let p := fun i b => (x i b).start
    exact read_front al a (semanticsFront J) cl (ι := ι) (L := L)
      (fun i => semantics_link (B i) (p i))
      (fun i b t => (semantics_leaf (B i) (p i) b t).trans ((x i b).spec t))
      (fun b => (h b).2) (.inl s)

theorem raised_observed {L : I → Board J → Prop} (x : ∀ i, FixedTable K (L i))
    (h : Observed al a ι (fun i => forgetBand (x i))) :
    Observed al a ι (fun i => forgetBand (raiseNot (x i))) := by
  have p : Primrec (fun u : Shape => (u.1,K.lo,(larger K).width)) := by program
  exact ⟨known_map h.1 p,(observed_neg h).2⟩

end Effective
end Index
