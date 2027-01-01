module
public import Index.SerialWords
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost
set_option maxHeartbeats 1000000
variable {J K : Band} {X A Q Z : Type} {e : Edges X}

variable {l : X → Option A} {P : List A → Prop} {x : X}

def Stops (e : Edges X) (l : X → Option A) := Pass false e l (fun _ => True)

theorem pass_iff : Pass false e l P x ↔ Stops e l x ∧ ∀ t, Path e l x t → P t := by
  constructor
  · exact fun h => ⟨pass_mono (fun _ _ => trivial) h,pass_all h⟩
  · rintro ⟨s,a⟩
    unfold Stops at s
    generalize h : (fun _ : List A => True) = R at s
    clear h
    induction s generalizing P with
    | done d => exact .done d (a _ (.done d))
    | @more R x u S d r _ ih =>
      exact .more d (S := e false x) (fun _ => id) (fun y z =>
        ih y (r y z) (fun _ p => a _ (.more d z p)))

theorem pass_join (h : Stops e l x) (Y : List A → Bool → Prop) (i : Bool) :
    Pass i e l (fun t => Y t i) x ↔
      bitJoin (fun t : Subtype (Path e l x) => Y t.val) i := by
  cases i
  · rw [pass_iff,and_iff_right h]
    exact ⟨fun u t => u _ t.property,fun u t p => u ⟨t,p⟩⟩
  · rw [pass_some]
    exact ⟨fun ⟨t,p,a⟩ => ⟨⟨t,p⟩,a⟩,fun ⟨t,a⟩ => ⟨_,t.property,a⟩⟩

def guesses (B : Reader A Z) : Scan (Slots A) (Bool × Z) where
  next r S q := ∃ a, S (.inl (r.1,a)) ∧ q = (r.1,B.next r.2 a)
  final q := B.final q.2

def beginAt (B : Reader A Z) (q : Bool × Z) := q.2 = B.start

theorem finish_unfold (B : Scan A Z) (s : Z → Prop) (t : List A) :
    finish B s t ↔ ∃ q, s q ∧ finish B (· = q) t := by
  induction t generalizing s with
  | nil => simp [finish]
  | cons a t ih =>
    change finish B (advance B s a) t ↔ ∃ q, s q ∧ finish B (advance B (· = q) a) t
    rw [ih]
    constructor
    · rintro ⟨u,⟨r,v,n⟩,w⟩
      exact ⟨_,v,(ih _).mpr ⟨_,⟨r,rfl,n⟩,w⟩⟩
    · rintro ⟨q,v,h⟩
      obtain ⟨u,⟨_,rfl,n⟩,w⟩ := (ih _).mp h
      exact ⟨_,⟨_,v,n⟩,w⟩

theorem guessed (B : Reader A Z) (d : Display A) (i : Bool) (z : Z) :
    finish (guesses B) (· = (i,z)) d ↔
      ∃ t, List.Forall₂ (fun a S => S (.inl (i,a))) t d ∧ B.final (t.foldl B.next z) := by
  induction d generalizing z with
  | nil => simp [finish,guesses]
  | cons S d ih =>
    rw [show finish (guesses B) (· = (i,z)) (S::d) =
      finish (guesses B) (advance (guesses B) (· = (i,z)) S) d from rfl,finish_unfold]
    constructor
    · rintro ⟨q,⟨_,rfl,a,g,rfl⟩,w⟩
      obtain ⟨t,f,v⟩ := (ih _).mp w
      exact ⟨a::t,.cons g f,v⟩
    · rintro ⟨t,f,v⟩
      obtain ⟨a,t,g,r,rfl⟩ := List.forall₂_cons_right_iff.mp f
      exact ⟨_,⟨_,rfl,a,g,rfl⟩,(ih _).mpr ⟨_,r,v⟩⟩

theorem guessed_exact (B : Reader A Z) (d : Display A) :
    finish (guesses B) (beginAt B) d ↔ ∃ t, Reads B t ∧ SupportsLower t d := by
  rw [finish_unfold]
  constructor
  · rintro ⟨⟨i,z⟩,a,h⟩
    change z = B.start at a
    subst z
    obtain ⟨t,f,w⟩ := (guessed _ _ _ _).mp h
    exact ⟨t,w,i,f⟩
  · rintro ⟨t,w,i,f⟩
    exact ⟨(i,B.start),rfl,(guessed _ _ _ _).mpr ⟨_,f,w⟩⟩

def blockOrder (s t : Block A) : Prop := match s,t with
  | none,none => True
  | some a,some b => ∀ i, a i → b i
  | _,_ => False

theorem positive_scan (J : Band) (B : Reader A Z) :
    OrderedTest blockOrder (wordScan J (guesses B)) := by
  rintro s (_|a) (_|b) r U
  · exact id
  · contradiction
  · contradiction
  · rintro ⟨u,h,w⟩
    refine ⟨u,?_,w⟩
    intro q j
    obtain ⟨v,l,c,d,g⟩ := h q j
    exact ⟨v,l,c,r _ d,g⟩

-- A single finite test works on all carriers, including infinitely
-- branching frames. The path predicate can depend on the whole display.
def Tested (J : Band) (b : Bool) (P : Display A → Prop) :=
  ∃ (Y : Type) (_ : Fintype Y) (B : Test J (Block A) Y) (q : Y),
    OrderedTest blockOrder B ∧ ∀ (X : Type) (e : Edges X) (l : X → Block A) x,
      Win (choiceGame b e l B) true (x,q) ↔ Pass b e l P x

theorem lower_test (J : Band) (b : Bool) (L : List A → Prop) (h : WordRegular L) :
    Tested J b (fun d => ∃ t, L t ∧ SupportsLower t d) := by
  obtain ⟨Z,f,B,a⟩ := h
  have eq : finish (guesses B) (beginAt B) = (fun d => ∃ t, L t ∧ SupportsLower t d) := by
    funext d
    apply propext
    rw [guessed_exact]
    exact exists_congr fun t => and_congr (a t) Iff.rfl
  rw [← eq]
  exact ⟨_,inferInstance,_,beginAt B,positive_scan J B,fun _ _ _ _ => scan_exact J _ _⟩

variable [Fintype Q] [Fintype A]

theorem enlarged_paths (J : Band) :
    Tested J false (Enlarged (Q := Q) (A := A)) :=
  lower_test J false Vertex (language_of (build_vertex Q A) (by simp))

theorem invariant_paths [Fintype Z] (J : Band) (B : Reader (Glyph Q A) Z) (i : Bool) :
    Tested J i (fun d => bit (Reads B) d i) := by
  have v : WordRegular (Vertex (Q := Q) (G := A)) :=
    language_of (build_vertex Q A) (by simp)
  obtain ⟨S,f,T,e⟩ := v
  let R : Reader (Glyph Q A) (S × Z) := ⟨(T.start,B.start),
    fun z a => (T.next z.1 a,B.next z.2 a),fun z => T.final z.1 ∧ (B.final z.2 ↔ i = true)⟩
  have both : ∀ (x : Text Q A) z, x.foldl R.next z =
      (x.foldl T.next z.1,x.foldl B.next z.2) := by
    intro x
    induction x with
    | nil => exact fun _ => rfl
    | cons a x ih => exact fun z => ih _
  have eq : ∀ x, Reads R x ↔ Vertex x ∧ (Reads B x ↔ i = true) := by
    intro x
    rw [← e]
    unfold Reads
    rw [both]
  have u := lower_test J i (Reads R) ⟨_,inferInstance,R,fun _ => Iff.rfl⟩
  have p : (fun d => ∃ x, Reads R x ∧ SupportsLower x d) = fun d => bit (Reads B) d i := by
    funext d
    apply propext
    exact exists_congr fun x => by rw [eq,and_assoc,and_left_comm]; tauto
  rw [p] at u
  exact u

end SerialProof
end Index
