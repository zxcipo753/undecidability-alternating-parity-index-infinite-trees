module
public import Index.ClausePrograms
@[expose] public section
namespace Index
namespace Effective
open Compile

variable {A X Y : Type} {J : Band} {n : ℕ}

theorem map_cross {U V : Type} (f : X → U) (g : Y → V) (l : List X) (m : List Y) :
    (cross l m).map (fun p => (f p.1,g p.2)) = cross (l.map f) (m.map g) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [cross,List.map_map,Function.comp_def] at *; exact ih

theorem fin_ids (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem <;> simp

theorem mapped_subsets [DecidableEq X] (l : List X) (f : X → Y) (h : l.Nodup) :
    (assignments l).map (fun v => (l.filter v).map f) = subsets (l.map f) := by
  induction l with
  | nil => simp [assignments,subsets]
  | cons x l ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    have ok : ∀ b v, l.filter (fun i => if i = x then b else v i) = l.filter v := by
      intro b v
      exact List.filter_congr fun i e => ite_eq_right (show i ≠ x from fun eq => ne (eq ▸ e))
    simp only [assignments,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.map_append,List.map_map,Function.comp_def,List.map_cons,subsets,← ih nd,
      List.filter_cons,ok,ite_true,Bool.false_eq_true,ite_false]

def atoms (J : Band) (n : ℕ) := listPair listBool (listPair (listFin n) (listFin J.width))

def support (v : Atom J (Fin n) → Bool) : List Key :=
  ((atoms J n).states.filter v).map key

theorem support_iff (v : Atom J (Fin n) → Bool) (i : Key) :
    i ∈ support v ↔ ∃ z, v z = true ∧ key z = i := by
  simp [support,(atoms J n).all]

theorem key_inj : Function.Injective (@key J n) := by
  rintro ⟨a,x,c⟩ ⟨b,y,d⟩
  simp [key,Fin.val_inj]

theorem support_inj : Function.Injective (@support J n) := by
  intro v w h
  funext z
  have a := fun f => support_iff (J := J) (n := n) f (key z)
  apply Bool.eq_iff_iff.mpr
  simpa only [a,key_inj.eq_iff,exists_eq_right] using
    (show key z ∈ support v ↔ key z ∈ support w by rw [h])

abbrev Slot (J : Band) (A : Type) (n : ℕ) := Fin n × A × (Atom J (Fin n) → Bool)

def column (al : Listing A) (x : Slot J A n) : Column :=
  (x.1.val,letterId al x.2.1,support x.2.2)

theorem column_inj (al : Listing A) : Function.Injective (@column A J n al) := by
  rintro ⟨i,a,v⟩ ⟨j,b,w⟩
  simp [column,Fin.val_inj,(letter_inj al).eq_iff,support_inj.eq_iff]

def columnsOf (l : List ℕ) (w n : ℕ) : List Column :=
  cross (List.range n) (cross l
    (subsets (cross [false,true] (cross (List.range n) (List.range w)))))

theorem columns_rec (l : List ℕ) : Primrec₂ (columnsOf l) := by
  unfold Primrec₂ columnsOf
  program

theorem columns_eq (al : Listing A) (J : Band) (n : ℕ) :
    (columnsList al J n).states.map (column al) = columnsOf (alphabet al) J.width n := by
  have nd : (atoms J n).states.Nodup :=
    List.Nodup.product (show [false,true].Nodup by decide)
      ((List.nodup_finRange _).product (List.nodup_finRange _))
  have e : (atoms J n).states.map key =
      cross [false,true] (cross (List.range n) (List.range J.width)) := by
    change (cross [false,true] (cross (List.finRange n) (List.finRange J.width))).map
      (fun p => (id p.1, (fun q : Fin n × Fin J.width => (q.1.val,q.2.val)) p.2)) = _
    rw [map_cross id (fun q : Fin n × Fin J.width => (q.1.val,q.2.val)),
      map_cross Fin.val Fin.val,fin_ids,fin_ids,List.map_id]
  change (cross (List.finRange n) (cross al.states (assignments (atoms J n).states))).map
    (fun p => (p.1.val,(fun z : A × (Atom J (Fin n) → Bool) => (letterId al z.1,support z.2)) p.2)) = _
  rw [map_cross Fin.val (fun z : A × (Atom J (Fin n) → Bool) => (letterId al z.1,support z.2)),
    map_cross (letterId al) support,fin_ids]
  have hs : (assignments (atoms J n).states).map support = _ :=
    mapped_subsets (atoms J n).states key nd
  rw [hs,e]
  rfl

theorem map_idx {f : X → Y} [BEq X] [LawfulBEq X] [BEq Y] [LawfulBEq Y]
    (h : Function.Injective f) (l : List X) (x : X) : (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons,List.idxOf_cons,ih]; split <;> split <;> simp_all [h.eq_iff]

end Effective
end Index
