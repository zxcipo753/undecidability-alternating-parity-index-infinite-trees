module
public import Index.Paths
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

abbrev AdviceCode := List ℕ × List (ℕ × Key)
abbrev RawTriple := Raw × Raw × Raw
abbrev File := ℕ × AdviceCode × AdviceCode
variable {n : ℕ}

def keys (r : Raw) := cross [false,true] (cross (List.range r.1) (List.range r.2.2.1))
def rowsN (r : Raw) := cross (subsets (List.range r.1))
  (subsets (cross (List.range r.1) (keys r)))

def adviceId (v : BitsRow J (Fin n)) : AdviceCode :=
  (((List.finRange n).filter v.1).map Fin.val,
    ((cross (List.finRange n) (atoms J n).states).filter v.2).map
      (fun z => (z.1.val,key z.2)))

theorem active_id (v : BitsRow J (Fin n)) (q : Fin n) :
    (adviceId v).1.contains q.val = true ↔ v.1 q = true := by
  simp [adviceId,Fin.val_inj]

theorem arc_id (v : BitsRow J (Fin n)) (q : Fin n) (z : Atom J (Fin n)) :
    (adviceId v).2.contains (q.val,key z) = true ↔ v.2 (q,z) = true := by
  simp [adviceId,mem_cross,(atoms J n).all,Fin.val_inj,key_inj.eq_iff]

theorem advice_inj : Function.Injective (@adviceId J n) := by
  intro v w e
  apply Prod.ext
  · funext q
    exact Bool.eq_iff_iff.mpr (by rw [← active_id,e,active_id])
  · funext z
    exact Bool.eq_iff_iff.mpr (by rw [← arc_id v z.1 z.2,e,arc_id])

def rawOf (al : Listing A) (d : FiniteTest A) := trialData al d.bits d.start

theorem keys_eq (al : Listing A) (d : FiniteTest A) :
    keys (rawOf al d) = (atoms d.band d.count).states.map key := by
  change _ = (cross [false,true] (cross (List.finRange d.count) (List.finRange d.band.width))).map
    (fun p => (id p.1,(fun q : Fin d.count × Fin d.band.width => (q.1.val,q.2.val)) p.2))
  rw [map_cross id (fun q : Fin d.count × Fin d.band.width => (q.1.val,q.2.val)),
    map_cross Fin.val Fin.val,fin_ids,fin_ids,List.map_id]
  rfl

theorem rows_eq (al : Listing A) (d : FiniteTest A) :
    rowsN (rawOf al d) = (rowBits (listFin d.count) d.band).states.map adviceId := by
  let n := d.count
  let l := cross (List.finRange n) (atoms d.band n).states
  let k := fun z : Fin n × Atom d.band (Fin n) => (z.1.val,key z.2)
  have nd : l.Nodup := List.Nodup.product (List.nodup_finRange _)
    (List.Nodup.product (show [false,true].Nodup by decide)
      ((List.nodup_finRange _).product (List.nodup_finRange _)))
  unfold rowsN
  rw [keys_eq]
  change _ = (cross (assignments (List.finRange n)) (assignments l)).map
    (fun p => ((fun v => ((List.finRange n).filter v).map Fin.val) p.1,
      (fun v => (l.filter v).map k) p.2))
  rw [map_cross (fun v => ((List.finRange n).filter v).map Fin.val)
    (fun v => (l.filter v).map k),mapped_subsets _ _ (List.nodup_finRange _),
    mapped_subsets _ _ nd,fin_ids]
  have eq : l.map k = cross (List.range n) ((atoms d.band n).states.map key) := by
    rw [← fin_ids]; exact map_cross Fin.val key _ _
  rw [eq]; rfl

abbrev Twins (A : Type) := Bool → FiniteTest A
def views (al : Listing A) (v : Twins A) (i : Bool) := asPresentation al (v i)
abbrev Record (al : Listing A) (v : Twins A) := Evidence (views al v)
def recordId (al : Listing A) {v : Twins A} (z : Record al v) :=
  code ((letterId al z.1,adviceId (z.2 false),adviceId (z.2 true)) : File)

theorem record_inj (al : Listing A) (v : Twins A) :
    Function.Injective (recordId al (v := v)) := by
  intro a b h
  obtain ⟨e,g⟩ := Prod.mk.inj (code_inj h)
  refine Prod.ext (letter_inj _ e) ?_
  funext j
  cases j
  · exact advice_inj (Prod.mk.inj g).1
  · exact advice_inj (Prod.mk.inj g).2

def records (al : Listing A) (x : RawTriple) :=
  (cross (alphabet al) (cross (rowsN x.2.1) (rowsN x.2.2))).map code

theorem records_rec (al : Listing A) : Primrec (records al) := by
  change Primrec (fun x => records al x)
  unfold records rowsN keys
  apply mapP
  · program
  · exact codeP .snd

def files (al : Listing A) (u : FiniteTest A) (v : Twins A) : RawTriple :=
  (rawOf al u,rawOf al (v false),rawOf al (v true))

theorem records_eq (al : Listing A) (u : FiniteTest A) (v : Twins A) :
    records al (files al u v) = (evidenceList al (views al v)).states.map (recordId al) := by
  let w := fun i => (rowBits (listFin (v i).count) (v i).band).states
  let both := fun z : BitsRow (v false).band (Fin (v false).count) ×
      BitsRow (v true).band (Fin (v true).count) => fun i : Bool =>
    Bool.rec (motive := fun j => BitsRow (v j).band (Fin (v j).count)) z.1 z.2 i
  let r := fun f : (i : Bool) → BitsRow (v i).band (Fin (v i).count) =>
    (adviceId (f false),adviceId (f true))
  have e : ((cross (w false) (w true)).map both).map r =
      cross (rowsN (rawOf al (v false))) (rowsN (rawOf al (v true))) := by
    rw [List.map_map,rows_eq,rows_eq]
    exact map_cross adviceId adviceId _ _
  have t := map_cross (letterId al) r al.states ((cross (w false) (w true)).map both)
  rw [e] at t
  exact (congrArg (List.map code) t.symm).trans (List.map_map)

def rawStep (r : Raw) (q a : ℕ) (p : Answers) :=
  r.2.2.2.2.any fun c => decide (c.1 = q) && decide (c.2.1 = a) && c.2.2.all p

def sourceD : Device Raw where
  states r := List.range r.1
  start r := r.2.2.2.1
  step := rawStep
  enum := rangeP .fst
  init := by program
  computeStep := by
    intro Y _ x q a p hx hq ha hp
    unfold rawStep
    refine anyP (sndP (sndP (sndP (sndP hx)))) (andP
      (andP (eqP (fstP .snd) (hq.comp .fst)) (eqP (fstP (sndP .snd)) (ha.comp .fst)))
      (allP (sndP (sndP .snd)) (hp.comp (fstP .fst) .snd)))

theorem raw_exact (al : Listing A) (d : FiniteTest A) :
    Implements sourceD (rawOf al d) (letterId al) (matrixTest (same al) d.bits) d.start Fin.val := by
  refine ⟨Fin.val_injective,fun q => List.mem_range.mpr q.isLt,rfl,?_⟩
  intro q a p
  simp only [sourceD,rawStep,rawOf,trialData,List.any_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true]
  simpa only [equalId,decide_eq_true_eq,key,exitKey] using (matrix_realizes al (same_id al) d.bits q a (fun z => p z = true)).symm
end Uniform
end Effective
end Index
