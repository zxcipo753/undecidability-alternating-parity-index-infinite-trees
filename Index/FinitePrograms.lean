module
public import Index.Source
public meta import Lean
@[expose] public section
namespace Index
namespace Effective

variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

theorem mapP {f : X → List Y} {g : X → Y → Z} (h : Primrec f)
    (k : Primrec (fun p : X × Y => g p.1 p.2)) :
    Primrec (fun x => (f x).map (g x)) := h.list_map k.to₂

theorem flatP {f : X → List Y} {g : X → Y → List Z} (h : Primrec f)
    (k : Primrec (fun p : X × Y => g p.1 p.2)) :
    Primrec (fun x => (f x).flatMap (g x)) := h.list_flatMap k.to₂

theorem filterP {f : X → List Y} {g : X → Y → Bool} (h : Primrec f)
    (k : Primrec (fun p : X × Y => g p.1 p.2)) :
    Primrec (fun x => (f x).filter (g x)) := by
  have a : Primrec₂ (fun x y => bif g x y then some y else none) :=
    (k.cond (Primrec.option_some.comp .snd) (.const none)).to₂
  exact (h.listFilterMap a).of_eq fun x => by
    induction f x with
    | nil => rfl
    | cons y l ih => simp only [Bool.cond_eq_ite] at ih; cases e : g x y <;> simp [e,ih]

theorem anyP {f : X → List Y} {g : X → Y → Bool} (h : Primrec f)
    (k : Primrec (fun p : X × Y => g p.1 p.2)) :
    Primrec (fun x => (f x).any (g x)) := by
  apply ((Primrec.nat_lt.comp (.const 0) (Primrec.list_length.comp (filterP h k))).decide).of_eq
  intro x
  apply Bool.eq_iff_iff.mpr; simp [List.length_pos_iff_exists_mem]

theorem allP {f : X → List Y} {g : X → Y → Bool} (h : Primrec f)
    (k : Primrec (fun p : X × Y => g p.1 p.2)) :
    Primrec (fun x => (f x).all (g x)) := by
  apply (Primrec.not.comp (anyP (g := fun x y => !g x y) h (Primrec.not.comp k))).of_eq
  intro x
  apply Bool.eq_iff_iff.mpr; simp

theorem hasP {f : X → List Y} {g : X → Y} [DecidableEq Y] (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x).contains (g x)) :=
  (anyP (g := fun x y => g x == y) h (Primrec.beq.comp (k.comp .fst) .snd)).of_eq
    (by intro x; apply Bool.eq_iff_iff.mpr; simp)

theorem fstP {f : X → Y × Z} (h : Primrec f) : Primrec (fun x => (f x).1) := .comp .fst h
theorem sndP {f : X → Y × Z} (h : Primrec f) : Primrec (fun x => (f x).2) := .comp .snd h

def cross (l : List X) (m : List Y) := l.flatMap fun x => m.map (x,·)

theorem crossP {f : X → List Y} {g : X → List Z} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => cross (f x) (g x)) :=
  flatP h (mapP (k.comp .fst) ((Primrec.snd.comp .fst).pair .snd))

def subsets : List X → List (List X)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

theorem subsets_rec : Primrec (@subsets X) := by
  have aux : Primrec₂ (fun (_ : List X) (p : X × List X × List (List X)) =>
      p.2.2 ++ p.2.2.map (p.1 :: ·)) :=
    (Primrec.list_append.comp (sndP (sndP .snd)) (mapP (g := fun p : List X × X × List X × List (List X) => (p.2.1 :: ·)) (sndP (sndP .snd))
      (Primrec.list_cons.comp (fstP (sndP .fst)) .snd))).to₂
  apply (Primrec.list_rec .id (.const [[]]) aux).of_eq
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [id_eq,subsets] at *; rw [ih]

omit [Primcodable X] in
theorem mem_subsets (l : List X) (p : X → Bool) : l.filter p ∈ subsets l := by
  induction l with
  | nil => simp [subsets]
  | cons x l ih =>
    cases h : p x
    · simp [subsets,h,ih]
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,by simp [h]⟩)

omit [Primcodable X] [Primcodable Y] in
theorem mem_cross (l : List X) (m : List Y) (p : X × Y) :
    p ∈ cross l m ↔ p.1 ∈ l ∧ p.2 ∈ m := by cases p; simp [cross]

theorem addP {f : X → ℕ} {g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) + (g x)) := Primrec.nat_add.comp h k

theorem mulP {f : X → ℕ} {g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) * (g x)) := Primrec.nat_mul.comp h k

theorem subP {f : X → ℕ} {g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) - (g x)) := Primrec.nat_sub.comp h k

theorem modP {f : X → ℕ} {g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) % (g x)) := Primrec.nat_mod.comp h k

theorem powP {f : X → ℕ} {g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) ^ (g x)) := pow_variable.comp h k

theorem leP {f : X → ℕ} {g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => decide ((f x) ≤ (g x))) := Primrec.nat_le.decide.comp h k

theorem ltP {f : X → ℕ} {g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => decide ((f x) < (g x))) := Primrec.nat_lt.decide.comp h k

theorem eqP [DecidableEq Y] {f : X → Y} {g : X → Y} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => decide ((f x) = (g x))) := Primrec.eq.decide.comp h k

theorem andP {f : X → Bool} {g : X → Bool} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) && (g x)) := Primrec.and.comp h k

theorem orP {f : X → Bool} {g : X → Bool} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) || (g x)) := Primrec.or.comp h k

theorem notP {f : X → Bool} (h : Primrec f) :
    Primrec (fun x => !(f x)) := Primrec.not.comp h

theorem appendP {f : X → List Y} {g : X → List Y} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) ++ (g x)) := Primrec.list_append.comp h k

theorem consP {f : X → Y} {g : X → List Y} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x) :: (g x)) := Primrec.list_cons.comp h k

theorem sizeP {f : X → List Y} (h : Primrec f) :
    Primrec (fun x => (f x).length) := Primrec.list_length.comp h

theorem rangeP {f : X → ℕ} (h : Primrec f) :
    Primrec (fun x => List.range (f x)) := Primrec.list_range.comp h

theorem getP {f : X → List Y} {g : X → ℕ} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x)[(g x)]?) := Primrec.list_getElem?.comp h k

theorem fallbackP {f : X → Option Y} {g : X → Y} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x).getD (g x)) := Primrec.option_getD.comp h k

theorem lookupP [DecidableEq Y] [BEq Y] [LawfulBEq Y] {f : X → Y} {g : X → List (Y × Z)} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (g x).lookup (f x)) := by
  apply (Primrec.listLookup.comp h k).of_eq
  intro x
  induction g x with
  | nil => rfl
  | cons z l ih => simp only [List.lookup,ih]; split <;> split <;> simp_all

theorem idxP [DecidableEq Y] {f : X → List Y} {g : X → Y} (h : Primrec f) (k : Primrec g) :
    Primrec (fun x => (f x).idxOf (g x)) := Primrec.list_idxOf.comp k h

theorem someP {f : X → Y} (h : Primrec f) :
    Primrec (fun x => some (f x)) := Primrec.option_some.comp h

theorem isSomeP {f : X → Option Y} (h : Primrec f) :
    Primrec (fun x => (f x).isSome) := Primrec.option_isSome.comp h

theorem decodeP {f : X → ℕ} (h : Primrec f) :
    Primrec (fun x => (Encodable.decode (f x) : Option Y)) := Primrec.decode.comp h

theorem subsetP {f : X → List Y} (h : Primrec f) :
    Primrec (fun x => subsets (f x)) := subsets_rec.comp h

open Lean Elab Tactic Meta in
elab "program_step" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOf ``Primrec do failure
  let f := ty.appArg!
  let b := (if f.isLambda then f.bindingBody! else mkApp f (.bvar 0)).headBeta.consumeMData
  let rule ← if !b.hasLooseBVars then pure ``Primrec.const
    else if b.isBVar then pure ``Primrec.id
    else match b.getAppFn.constName? with
    | some ``Prod.fst => pure ``fstP
    | some ``Prod.snd => pure ``sndP
    | some ``Prod.mk => pure ``Primrec.pair
    | some ``cond => pure ``Primrec.cond
    | some ``List.map => pure ``mapP
    | some ``List.flatMap => pure ``flatP
    | some ``List.filter => pure ``filterP
    | some ``List.any => pure ``anyP
    | some ``List.all => pure ``allP
    | some ``cross => pure ``crossP
    | some ``List.contains => pure ``hasP
    | some ``HAdd.hAdd => pure ``addP
    | some ``HMul.hMul => pure ``mulP
    | some ``HSub.hSub => pure ``subP
    | some ``HMod.hMod => pure ``modP
    | some ``HPow.hPow => pure ``powP
    | some ``Decidable.decide =>
      match b.getAppArgs[0]!.getAppFn.constName? with
      | some ``LE.le => pure ``leP
      | some ``LT.lt => pure ``ltP
      | _ => pure ``eqP
    | some ``Bool.and => pure ``andP
    | some ``Bool.or => pure ``orP
    | some ``Bool.not => pure ``notP
    | some ``HAppend.hAppend => pure ``appendP
    | some ``List.cons => pure ``consP
    | some ``List.length => pure ``sizeP
    | some ``List.range => pure ``rangeP
    | some ``getElem? => pure ``getP
    | some ``Option.getD => pure ``fallbackP
    | some ``List.lookup => pure ``lookupP
    | some ``List.idxOf => pure ``idxP
    | some ``Option.some => pure ``someP
    | some ``Option.isSome => pure ``isSomeP
    | some ``Encodable.decode => pure ``decodeP
    | some ``subsets => pure ``subsetP
    | _ => failure
  replaceMainGoal (← goal.applyConst rule)

macro "program" : tactic => `(tactic| repeat' program_step)

end Effective
end Index
