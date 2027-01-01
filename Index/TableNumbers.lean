module
public import Index.Numbers
public import Index.MachineCover
@[expose] public section
namespace Index
namespace Compile
variable {A X : Type} {L : Tree A → Prop}

structure FiniteTest (A : Type) where
  band : Band
  count : ℕ
  start : Fin count
  bits : Matrix band A count

def same (al : Listing A) (a b : A) :=
  letI := al.eq
  decide (a = b)

theorem same_iff (al : Listing A) (a b : A) : same al a b = true ↔ a = b := by
  let _ := al.eq
  exact decide_eq_true_iff

def language (al : Listing A) (d : FiniteTest A) :=
  Accept (matrixTest (same al) d.bits) d.start

def asPresentation (al : Listing A) (d : FiniteTest A) : Presentation (language al d) :=
  candidate al (same al) d.bits d.start

def flatten (x : Presentation L) : FiniteTest A :=
  ⟨x.band,x.states.states.length,stateNumber x.states x.start,fun z =>
    x.table.read (x.states.states.get z.1) z.2.1 (fun w =>
      z.2.2 (w.1,stateNumber x.states w.2.1,w.2.2))⟩

theorem flatten_exact (al : Listing A) (x : Presentation L) : language al (flatten x) = L := by
  classical
  funext t
  apply propext
  refine Iff.trans ?_ (x.spec t)
  let e := stateNumber x.states
  have inject : Function.Injective e := Function.LeftInverse.injective
    (g := x.states.states.get) (state_number x.states)
  let embedAtom := fun z : Atom x.band x.State => (z.1,e z.2.1,z.2.2)
  refine embed (run_bound x.test t) (H := run (matrixTest (same al) (flatten x).bits) t)
    (fun v => (v.1,e v.2)) (by
      rintro ⟨u,i⟩ ⟨v,j⟩ h
      have z : (u,e i) = (v,e j) := h
      exact Prod.ext (Prod.mk.inj z).1 (inject (Prod.mk.inj z).2)) ?_ ([],x.start)
  rintro ⟨u,i⟩ P
  let v := fun z => decide (exits x.band u P z)
  have inv : x.states.states.get (e i) = i := state_number _ _
  constructor
  · intro a
    refine ⟨t u,v,(same_iff _ _ _).mpr rfl,?_,fun _ k => of_decide_eq_true k⟩
    change x.table.read (x.states.states.get (e i)) (t u) (fun z => v (embedAtom z)) = true
    rw [inv,x.table.spec]
    exact x.test.mono _ _ _ _ (fun _ l => decide_eq_true l) a
  · rintro ⟨b,w,l,d,a⟩
    obtain rfl := (same_iff _ _ _).mp l
    change x.table.read (x.states.states.get (e i)) _ (fun z => w (embedAtom z)) = true at d
    rw [inv,x.table.spec] at d
    exact x.test.mono _ _ _ _ (fun z => a (embedAtom z)) d

def columnsList (al : Listing A) (J : Band) (n : ℕ) :=
  listPair (listFin n) (listPair al
    (listBits (listPair listBool (listPair (listFin n) (listFin J.width)))))

def fetch (s : Listing X) (l : List Bool) (x : X) :=
  l[(stateNumber s x).val]?.getD false

theorem fetch_map (s : Listing X) (f : X → Bool) : fetch s (s.states.map f) = f := by
  funext x
  have e : s.states[(stateNumber s x).val] = x := state_number s x
  simp only [fetch,List.getElem?_map,List.getElem?_eq_getElem (stateNumber s x).isLt,e,
    Option.map_some,Option.getD_some]

abbrev TapeCode := ℕ × ℕ × ℕ × ℕ × List Bool

def save (al : Listing A) (d : FiniteTest A) : TapeCode :=
  (d.band.lo,d.band.width,d.count,d.start.val,(columnsList al d.band d.count).states.map d.bits)

def restore (al : Listing A) (r : TapeCode) : Option (FiniteTest A) :=
  let (k,w,n,q,l) := r
  if h : 2 ≤ w ∧ 0 < n then
    And.casesOn (motive := fun _ => Option (FiniteTest A)) h fun hw hn =>
      let J : Band := ⟨k,w,hw⟩
      some (FiniteTest.mk J n (boundedIndex _ hn q) (fetch (columnsList al J n) l))
  else none

theorem restore_save (al : Listing A) (d : FiniteTest A) : restore al (save al d) = some d := by
  rcases d with ⟨⟨k,w,h⟩,n,q,p⟩
  have v : 2 ≤ w ∧ 0 < n := ⟨h,Nat.zero_lt_of_lt q.isLt⟩
  simp only [save,restore,dite_eq_left v,fetch_map]
  change some (FiniteTest.mk ⟨k,w,h⟩ n (boundedIndex _ (Nat.zero_lt_of_lt q.isLt) q) p) = _
  rw [bounded_index _ q]

def number (al : Listing A) (x : Presentation L) : ℕ := Encodable.encode (save al (flatten x))

def readNumber (al : Listing A) (n : ℕ) : Option (FiniteTest A) :=
  (Encodable.decode n : Option TapeCode).bind (restore al)

theorem read_number (al : Listing A) (x : Presentation L) :
    readNumber al (number al x) = some (flatten x) := by
  rw [readNumber,number,Encodable.encodek,Option.bind_some,restore_save]

def meaningOf (al : Listing A) (n : ℕ) (t : Tree A) :=
  ∃ d, readNumber al n = some d ∧ language al d t

theorem meaning_number (al : Listing A) (x : Presentation L) : meaningOf al (number al x) = L := by
  funext t
  simp [meaningOf,read_number,flatten_exact]

end Compile
end Index
