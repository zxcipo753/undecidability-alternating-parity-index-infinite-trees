module
public import Index.MatrixPrograms
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {A : Type} {J : Band} {n : ℕ}

def markedColumns (l : List ℕ) (w n : ℕ) (v : List Bool) :=
  let cs := columnsOf l w n
  cs.filter fun c => v[cs.idxOf c]?.getD false

theorem marked_eq (al : Listing A) (J : Band) (n : ℕ) (v : List Bool) :
    markedColumns (alphabet al) J.width n v =
      selected al (J := J) (n := n) (fetch (columnsList al J n) v) := by
  let s := columnsList al J n
  let _ := s.eq
  unfold markedColumns selected
  rw [← columns_eq,List.filter_map]
  apply congrArg (List.map _)
  apply List.filter_congr
  intro c _
  simp only [Function.comp_apply,map_idx (column_inj al)]
  rfl

def emptyData : Raw := (1,0,2,0,[])
def parseTable (l : List ℕ) (t : TapeCode) : Raw :=
  let w := t.2.1
  let n := t.2.2.1
  bif decide (2 ≤ w) && decide (0 < n) then
    (n,t.1,w,t.2.2.2.1 % n,markedColumns l w n t.2.2.2.2)
  else emptyData

def tableData (l : List ℕ) (k : ℕ) : Raw :=
  parseTable l ((Encodable.decode k : Option TapeCode).getD (0,0,0,0,[]))

theorem idx_col : Primrec₂ (fun (s : List Column) (c : Column) => s.idxOf c) := by
  have h : Primrec₂ (fun (s : List Column) (c : Column) => s.idxOf c) := by
    apply (Primrec.list_idxOf (α := Column)).swap.of_eq
    intro s c
    induction s with
    | nil => rfl
    | cons a l ih =>
      unfold Function.swap at *
      simp only [List.idxOf_cons,ih]
      split <;> split <;> simp_all
  exact h

theorem select_rec :
    Primrec₂ (fun (cs : List Column) (v : List Bool) =>
      cs.filter fun c => v[cs.idxOf c]?.getD false) := by
  unfold Primrec₂
  apply filterP .fst
  exact fallbackP (getP (sndP .fst) (idx_col.comp (fstP .fst) .snd)) (.const false)

theorem table_rec (l : List ℕ) : Primrec (tableData l) := by
  change Primrec (fun k => tableData l k)
  have p : Primrec (parseTable l) := by
    change Primrec (fun t => parseTable l t)
    unfold parseTable
    dsimp only
    program
    exact select_rec.comp ((columns_rec l).comp (by program) (by program)) (by program)
  exact p.comp (Primrec.option_getD.comp Primrec.decode (.const _))

theorem parse_ok (al : Listing A) (k : ℕ) :
    tableData (alphabet al) k = match readNumber al k with
      | none => emptyData
      | some d => trialData al d.bits d.start := by
  unfold tableData readNumber
  cases Encodable.decode (α := TapeCode) k with
  | none => rfl
  | some t =>
    rcases t with ⟨j,w,m,q,v⟩
    simp only [restore,Option.getD_some,Option.bind_some,parseTable,Bool.cond_eq_ite,
      Bool.and_eq_true,decide_eq_true_eq]
    split
    next h =>
      let K : Band := ⟨j,w,h.1⟩
      rw [marked_eq al K m v]
      rfl
    next => rfl

theorem same_id (al : Listing A) (x y : A) :
    equalId (letterId al x) (letterId al y) = same al x y := by
  apply Bool.eq_iff_iff.mpr
  simp [equalId,(letter_inj al).eq_iff,same_iff]

theorem table_reflects (al : Listing A) (a : A) (k : ℕ) :
    Reflects al a equalId (tableData (alphabet al) k) (decodeTable al k) := by
  rw [parse_ok]
  cases h : readNumber al k with
  | none =>
    change Reflects al a equalId emptyData (decodeTable al k)
    constructor
    · unfold decodeTable
      split
      next he =>
        change (1,0,2) = (count listUnit,0,2)
        rw [count_eq,Fintype.card_unit]
      next he => simp [h] at he
    · let B : Test (⟨0,2,le_rfl⟩ : Band) A (Fin 1) :=
        ⟨fun _ _ _ => False,fun _ _ _ _ _ => id⟩
      have r : Realizes al equalId [] B := by intro q b P; simp [B]
      intro g
      refine (evaluate_exact al a r 0 g).trans ?_
      unfold Accept
      rw [one_step (run_bound _ _)]
      simp [run,B,meaningOf,h]
  | some d =>
    change Reflects al a equalId (trialData al d.bits d.start) (decodeTable al k)
    have t := trial_reflects al a (same_id al) d.bits d.start
    constructor
    · unfold decodeTable
      split
      next he => simp [h] at he
      next u he =>
        have eq := Option.some.inj (he.symm.trans h)
        subst u
        exact t.1
    · intro g
      exact (t.2 g).trans (by simp [meaningOf,h,language])

end Effective
end Index
