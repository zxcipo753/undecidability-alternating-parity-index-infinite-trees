module
public import Index.InputCode
public import Index.Source
@[expose] public section
namespace Index

abbrev NumericInput := ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × Bool × ℕ × ℕ)

def storeRow {n : ℕ} (r : Rule n) : ℕ × Bool × ℕ × ℕ :=
  (r.1.val,r.2.1,r.2.2.1.val,r.2.2.2.val)

def storeInput (d : InputCode) : NumericInput :=
  (d.band.lo,d.band.width,d.size,d.start.val,d.priority.map Fin.val,d.rows.map storeRow)

def boundedIndex (n : ℕ) (pos : 0 < n) (v : ℕ) : Fin n := ⟨v % n,Nat.mod_lt _ pos⟩

def loadRow (n : ℕ) (pos : 0 < n) (r : ℕ × Bool × ℕ × ℕ) : Rule n :=
  (boundedIndex n pos r.1,r.2.1,boundedIndex n pos r.2.2.1,boundedIndex n pos r.2.2.2)

theorem loadInput_pos {w : ℕ} (hw : 2 ≤ w) : 0 < w :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hw

def loadInput (r : NumericInput) : Option InputCode :=
  let (k,w,n,q,h,l) := r
  if v : 2 ≤ w ∧ 0 < n then
    some (InputCode.mk ⟨k,w,v.1⟩ n (boundedIndex n v.2 q)
      (h.map (boundedIndex w (loadInput_pos v.1)))
      (l.map (loadRow n v.2)))
  else none

theorem bounded_index {n : ℕ} (h : 0 < n) (x : Fin n) : boundedIndex n h x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem load_input (d : InputCode) : loadInput (storeInput d) = some d := by
  rcases d with ⟨⟨k,w,h⟩,n,q,p,r⟩
  have v : 2 ≤ w ∧ 0 < n := ⟨h,Nat.zero_lt_of_lt q.isLt⟩
  have e : boundedIndex w (loadInput_pos h) ∘ Fin.val = id := funext (bounded_index _)
  have f : loadRow n v.2 ∘ storeRow = id := by
    funext x
    simp only [Function.comp_apply,loadRow,storeRow,bounded_index,id_eq]
  dsimp only [storeInput,loadInput]
  rw [dite_eq_left_of_eq_true (eq_true v)]
  change some (InputCode.mk ⟨k,w,v.1⟩ n (boundedIndex n v.2 q)
    ((p.map Fin.val).map (boundedIndex w (loadInput_pos v.1)))
    ((r.map storeRow).map (loadRow n v.2))) = _
  simp only [List.map_map,e,f,List.map_id]
  rw [bounded_index v.2 q]

def numberInput (d : InputCode) := Encodable.encode (storeInput d)

def readInput (n : ℕ) : Option InputCode :=
  (Encodable.decode n : Option NumericInput).bind loadInput

theorem number_roundtrip (d : InputCode) : readInput (numberInput d) = some d := by
  rw [readInput,numberInput,Encodable.encodek,Option.bind_some,load_input]

def numericSearch (J : Band) (n k : ℕ) : Bool :=
  match readInput n with
  | none => false
  | some d => inputSearch J d k

def NumericalIndex (J : Band) (n : ℕ) :=
  ∃ d, readInput n = some d ∧ Recognizes J (inputLanguage d)

theorem numeric_search (J : Band) (n : ℕ) :
    (∃ k, numericSearch J n k = true) ↔ NumericalIndex J n := by
  unfold numericSearch NumericalIndex
  generalize readInput n = o
  cases o with
  | none => simp
  | some d => simpa using input_search J d

theorem numeric_compilation {J K : Band} {Q : Type} {B : Test K Bool Q}
    (s : Listing Q) (b : BoolTable B) (q : Q) :
    NumericalIndex J (numberInput (compileInput s b q)) ↔ Recognizes J (Accept B q) := by
  have e : inputLanguage (compileInput s b q) = Accept B q :=
    funext (fun t => propext (compile_input s b q t))
  simp [NumericalIndex,number_roundtrip,e]

variable {A Y : Type} {L : Tree A → Prop}

def inverseTable (f : Y → A) (x : Presentation L) :
    Presentation (fun t => L (f ∘ t)) :=
  ⟨x.band,x.State,x.states,pull x.test f,
    ⟨fun q y => x.table.read q (f y),fun q y => x.table.spec q (f y)⟩,x.start,
    fun t => x.spec (f ∘ t)⟩

def upwardCheck {H : Tree Bool → Prop} (x : Presentation H) :=
  included (listPair listBool listBool) (inverseTable Prod.fst x)
    (inverseTable (fun a => a.1 || a.2) x)

theorem upward_check {H : Tree Bool → Prop} (x : Presentation H) :
    upwardCheck x = true ↔ UpwardBits H := by
  rw [upwardCheck,included_exact]
  constructor
  · intro h s t e a
    have eq : (fun z : Bool × Bool => z.1 || z.2) ∘ (fun u => (s u,t u)) = t := by
      funext u
      exact (show ∀ x y : Bool, (x = true → y = true) → (x || y) = y by decide) _ _ (e u)
    exact eq ▸ h (fun u => (s u,t u)) a
  · intro h t
    apply h
    intro u e
    simp only [Function.comp_apply] at *
    simp [e]

end Index
