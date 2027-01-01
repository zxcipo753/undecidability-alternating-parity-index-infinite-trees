module
public import Index.FrameSize
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 350000
variable {J K : Band} {A V X I : Type}

variable (al : Listing A) (a : A) (R : A → A → Prop) {n : ℕ}

def readLetter (l : NodesN) (i : ℕ) := al.states[l[i]?.getD 0]?.getD a

def positives (f : A → Bool) :=
  (List.range al.states.length).filter fun i => f (al.states[i]?.getD a)

def atomTable :=
  (listBits al).states.map fun f =>
    (letterId (listBits al) f,positives al a f,f a)

def facts (n : ℕ) (l : NodesN) : EdgeN :=
  ((cross (atomTable al a) (List.range n)).filter fun z =>
    let i := l[z.2]?.getD 0
    bif decide (i < al.states.length) then z.1.2.1.contains i else z.1.2.2).map
      (fun z => (z.1.1,z.2))

theorem facts_rec : Primrec₂ (facts al a) := by
  unfold Primrec₂ facts
  apply mapP
  · apply filterP
    · program
    · dsimp only
      program
  · program

theorem facts_spec (l : NodesN) (f : A → Bool) (x : Fin n) :
    (letterId (listBits al) f,x.val) ∈ facts al a n l ↔ f (readLetter al a l x.val) = true := by
  simp only [facts,List.mem_map,List.mem_filter,mem_cross,atomTable,Prod.exists,
    Prod.mk.injEq,List.mem_range,(listBits al).all,true_and]
  have t (i : ℕ) :
      (bif decide (i < al.states.length) then (positives al a f).contains i else f a) =
        f (al.states[i]?.getD a) := by
    by_cases h : i < al.states.length
    · apply Bool.eq_iff_iff.mpr
      simp [positives,h]
    · simp [h]
  constructor
  · rintro ⟨i,r,b,y,⟨⟨⟨g,eq⟩,_⟩,h⟩,rfl,rfl⟩
    obtain ⟨u,rfl,rfl⟩ := eq
    obtain rfl := letter_inj (listBits al) u
    exact (t _).symm.trans h
  · intro h
    exact ⟨_,_,_,_,⟨⟨⟨f,rfl,rfl,rfl⟩,x.isLt⟩,(t _).trans h⟩,rfl,rfl⟩

def board (n : ℕ) (l : NodesN) (b : EdgeN) : Frame Unit A (Fin n) :=
  ⟨fun x => readLetter al a l x.val,fun _ x y => (x.val,y.val) ∈ b⟩

def lowDegree (n : ℕ) (b : EdgeN) :=
  let r := List.range n
  r.all fun x => r.any fun y => r.any fun z =>
    r.all fun w => !b.contains (x,w) || (decide (w=y) || decide (w=z))

theorem low_rec : Primrec₂ lowDegree := by
  unfold Primrec₂ lowDegree
  dsimp only
  program

theorem low_spec (l : NodesN) (b : EdgeN) :
    lowDegree n b = true ↔ degreeTwo (board al a n l b) := by
  simp only [lowDegree,List.all_eq_true,List.any_eq_true,every,some_point,
    Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,decide_eq_true_eq,
    Fin.val_inj]
  simp only [show ∀ p q : Prop, (¬p ∨ q) ↔ (p → q) from fun p q => by tauto]
  rfl

theorem all_boards (M : Frame Unit A (Fin n)) :
    ∃ l ∈ words (List.range al.states.length) n,
      ∃ b ∈ subsets (cross (List.range n) (List.range n)), board al a n l b = M := by
  let l := List.ofFn fun x => letterId al (M.label x)
  let g := fun z : ℕ × ℕ => decide (∃ x y : Fin n, x.val = z.1 ∧ y.val = z.2 ∧ M.edge () x y)
  have ok : ∀ i ∈ l, i ∈ List.range al.states.length := by
    intro i h
    obtain ⟨x,rfl⟩ := List.mem_ofFn.mp h
    exact List.mem_range.mpr (stateNumber al _).isLt
  refine ⟨l,by simpa only [show l.length = n from List.length_ofFn] using in_words ok,
    _,mem_subsets _ g,?_⟩
  have labels : (fun x : Fin n => readLetter al a l x.val) = M.label := by
    funext x
    simp only [readLetter,l,List.getElem?_ofFn,dite_eq_left x.isLt,Option.getD_some,letterId]
    rw [List.getElem?_eq_getElem (stateNumber al _).isLt]
    exact state_number _ _
  unfold board
  rw [labels]
  congr 1
  funext _ x y
  simp [g,mem_cross,Fin.val_inj,x.isLt,y.isLt]

def checksAt (binary : Bool) (j k p q n : ℕ) :=
  (words (List.range al.states.length) n).all fun l =>
    (subsets (cross (List.range n) (List.range n))).all fun b =>
      (binary && !lowDegree n b) || (List.range n).all fun x =>
        let m := (n,facts al a n l,b,b)
        !evaluateAt j m p x || evaluateAt k m q x

theorem checks_generic (binary : Bool) (m : ℕ) (ev ev' : Model → ℕ → ℕ → Bool)
    (a1 : Primrec (fun z : Model × ℕ × ℕ => ev z.1 z.2.1 z.2.2))
    (a2 : Primrec (fun z : Model × ℕ × ℕ => ev' z.1 z.2.1 z.2.2)) :
    Primrec (fun z : ℕ × ℕ × ℕ =>
      (words (List.range m) z.2.2).all fun l =>
      (subsets (cross (List.range z.2.2) (List.range z.2.2))).all fun b =>
      (binary && !lowDegree z.2.2 b) || (List.range z.2.2).all fun x =>
        !ev (z.2.2,facts al a z.2.2 l,b,b) z.1 x ||
        ev' (z.2.2,facts al a z.2.2 l,b,b) z.2.1 x) := by
  apply allP
  · exact words_rec.comp (.const _) (sndP .snd)
  apply allP
  · program
  apply orP
  · exact andP (.const _) (notP (low_rec.comp (sndP (sndP (fstP .fst))) .snd))
  apply allP
  · program
  have hm : Primrec (fun z : (((ℕ × ℕ × ℕ) × NodesN) × EdgeN) × ℕ =>
      (z.1.1.1.2.2,facts al a z.1.1.1.2.2 z.1.1.2,z.1.2,z.1.2)) := by
    program
    exact (facts_rec al a).comp (sndP (sndP (fstP (fstP .fst)))) (sndP (fstP .fst))
  exact orP (notP (a1.comp (hm.pair ((fstP (fstP (fstP .fst))).pair .snd))))
    (a2.comp (hm.pair ((fstP (sndP (fstP (fstP .fst)))).pair .snd)))

theorem checks_rec (binary : Bool) (j k : ℕ) :
    Primrec (fun z : ℕ × ℕ × ℕ => checksAt al a binary j k z.1 z.2.1 z.2.2) :=
  checks_generic al a binary al.states.length (evaluateAt j) (evaluateAt k)
    (evaluate_rec j) (evaluate_rec k)

theorem checks_exact (binary : Bool) (p : Mu J Unit A Empty) (q : Mu K Unit A Empty) :
    checksAt al a binary J.lo K.lo (number al R p) (number al R q) n = true ↔
      ∀ (M : Frame Unit A (Fin n)), (binary = true → degreeTwo M) →
        ∀ x, interp M p Empty.elim x → interp M q Empty.elim x := by
  have ev {H : Band} (z : Mu H Unit A Empty) (l : NodesN) (b : EdgeN) (x : Fin n) :
      evaluateAt H.lo (n,facts al a n l,b,b) (number al R z) x.val = true ↔
        interp (board al a n l b) z Empty.elim x := by
    rw [evaluate_correct al R (board al a n l b) () () _ _ _ (facts_spec al a l)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl),no_relabel]
  simp only [checksAt,List.all_eq_true,every,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,ev]
  constructor
  · intro h M d
    obtain ⟨l,u,b,v,rfl⟩ := all_boards al a M
    have c := (h l u b v).resolve_left fun z => z.2 ((low_spec al a l b).mpr (d z.1))
    exact fun x w => (c x).resolve_left (not_not.mpr w)
  · intro h l _ b _
    by_cases t : binary = true ∧ ¬ lowDegree n b = true
    · exact Or.inl t
    exact Or.inr fun x => or_iff_not_imp_left.mpr fun z =>
      h _ (fun y => (low_spec al a l b).mp (by by_contra g; exact t ⟨y,g⟩)) x (not_not.mp z)

end SyntaxCode
end Index
