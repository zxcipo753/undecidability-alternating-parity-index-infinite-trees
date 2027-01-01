module
public import Index.FixedTables
@[expose] public section
namespace Index

variable {J K : Band} {A D Q : Type} {B : Test K A Q}

def evenPair (J : Band) (width : 3 ≤ J.width) : Pair J true :=
  if e : EvenP J.lo = true then ⟨base J,⟨1,by omega⟩,Nat.lt_succ_self _,e⟩
  else ⟨⟨1,by omega⟩,⟨2,by omega⟩,Nat.lt_succ_self _,by
    change EvenP (J.lo+1) = true
    rw [parity_succ]; simpa using e⟩

theorem even_adjacent (width : 3 ≤ J.width) :
    color J (evenPair J width).high = color J (evenPair J width).low + 1 := by
  unfold evenPair
  split <;> rfl

abbrev BitsRow (K : Band) (Q : Type) := (Q → Bool) × Row K Q

def unpackRow (s : BitsRow K Q) : Advice K Q :=
  fun q => (s.1 q = true,fun z => s.2 (q,z) = true)

def rowBits (st : Listing Q) (K : Band) : Listing (BitsRow K Q) :=
  listPair (listBits st) (rowList K st)

def traceRead (st : Listing Q) (b : BoolTable B) (letter : D → A) (bits : D → BitsRow K Q)
    (a : Pair J true) (x : Watch K Q) (s : D) (w : Atom J (Watch K Q) → Bool) :=
  letI := st.eq
  letI := enumerated st
  let v := bits s
  decide (x = none →
      (∀ q, v.1 q = true → b.read q (letter s) (fun z => v.2 (q,z)) = true) ∧
      (∀ i, w (i,none,a.low) = true) ∧
      (∀ q, v.1 q = true → ∀ z : Atom K Q, v.2 (q,z) = true →
        w (z.1,some (z.2.1,z.2.2),a.low) = true)) &&
    decide (∀ q k, (x = none ∨ x = some (q,k)) → EvenP (color K k) = false →
      v.1 q = true → ∀ z : Atom K Q, v.2 (q,z) = true → color K z.2.2 ≤ color K k →
        w (z.1,some (z.2.1,k),marked a z.2.2 k) = true) &&
    decide (∀ q k, x = some (q,k) → v.1 q = true)

def traceTable (st : Listing Q) (b : BoolTable B) (letter : D → A) (bits : D → BitsRow K Q)
    (a : Pair J true) : BoolTable (traceTest B letter (unpackRow ∘ bits) a) where
  read := traceRead st b letter bits a
  spec := by
    intro x s w
    simp only [traceRead,Bool.and_eq_true,and_assoc,decide_eq_true_eq,b.spec,traceTest,localRule,unpackRow,Function.comp_apply]

def checkTable (width : 3 ≤ J.width) (st : Listing Q) (b : BoolTable B) (q : Q)
    (letter : D → A) (bits : D → BitsRow K Q) :
    FixedTable J (fun t : Tree D => Verified B q (letter ∘ t) ((unpackRow ∘ bits) ∘ t)) := by
  let a := evenPair J width
  let init := fun d => (bits d).1 q = true
  let probeStart : FixedTable J (fun t : Tree D => init (t [])) :=
    ⟨Unit,listUnit,letter_test J init,⟨fun _ d _ => (bits d).1 q,fun _ _ _ => Iff.rfl⟩,(),
      fun t => one_step (run_bound (letter_test J init) t) ([],())⟩
  let P := traceTest B letter (unpackRow ∘ bits) a
  let all : FixedTable J (Accept P none) :=
    ⟨_,listOption (listPair st (listFin K.width)),P,traceTable st b letter bits a,none,
      fun _ => Iff.rfl⟩
  exact fixedChange (fixedAnd probeStart all)
    (fun _ => ⟨fun z => check_trace (even_adjacent width) z.1 z.2,fun z => ⟨z.1,build_trace z⟩⟩)

def listTwo {S : Bool → Type} (l : ∀ i, Listing (S i)) : Listing (∀ i, S i) := by
  letI : ∀ i, DecidableEq (S i) := fun i => (l i).eq
  let f : S false × S true → ∀ i, S i := fun z i => Bool.rec z.1 z.2 i
  let both := listPair (l false) (l true)
  refine ⟨both.states.map f,fun x => List.mem_map.mpr ⟨(x false,x true),both.all _,?_⟩,
    inferInstance⟩
  funext i
  cases i <;> rfl

variable {V : Bool → Tree A → Prop}

abbrev Evidence (v : ∀ i, Presentation (V i)) :=
  A × ((i : Bool) → BitsRow (v i).band (v i).State)

def evidenceList (al : Listing A) (v : ∀ i, Presentation (V i)) : Listing (Evidence v) :=
  listPair al (listTwo (fun i => rowBits (v i).states (v i).band))

def evidenceSystem (v : ∀ i, Presentation (V i)) : Certificates A (Evidence v) V where
  letter _ := Prod.fst
  correct i t := Verified (v i).test (v i).start (Prod.fst ∘ t) (fun u => unpackRow ((t u).2 i))
  sound i t h := ((v i).spec _).mp ((advice_exact _ _ _).mpr ⟨_,h⟩)
  complete i t h := by
    classical
    obtain ⟨w,ok⟩ := (advice_exact _ _ _).mp (((v i).spec t).mpr h)
    let rows : ∀ j, Tree (Advice (v j).band (v j).State) := fun j =>
      if e : i = j then e ▸ w else fun _ _ => (False,fun _ => False)
    let t' : Tree (Evidence v) := fun u => (t u,fun j =>
      (fun q => decide (rows j u q).1,fun z => decide ((rows j u z.1).2 z.2)))
    have eq : (fun u => unpackRow ((t' u).2 i)) = w := by
      funext u q
      apply Prod.ext
      · simp [unpackRow,t',rows]
      · funext z; simp [unpackRow,t',rows]
    refine ⟨t',?_,rfl⟩
    rw [eq]
    exact ok

def evidenceTests (width : 3 ≤ J.width) (v : ∀ i, Presentation (V i)) (i : Bool) :
    FixedTable J ((evidenceSystem v).correct i) :=
  checkTable width (v i).states (v i).table (v i).start Prod.fst (fun d : Evidence v => d.2 i)

end Index
