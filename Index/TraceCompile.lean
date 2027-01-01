module
public import Index.TraceDevice
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

variable (al : Listing A) (u : FiniteTest A) (v : Twins A) (i : Bool)

theorem read_record (z : Record al v) :
    readFile i (recordId al z) = (letterId al z.1,adviceId (z.2 i)) := by
  cases i <;> simp [readFile,recordId]

theorem pick_files : pickRaw i (files al u v) = rawOf al (v i) := by cases i <;> rfl

def started (i : Bool) : Device RawTriple where
  states _ := [0]
  start _ := 0
  step x _ a _ := (readFile i a).2.1.contains (pickRaw i x).2.2.2.1
  enum := .const _
  init := .const _
  computeStep := by
    intro Y _ x q l p hx _ hl _
    have a : Primrec (fun y => (unpackN (l y) : File)) := unpackP hl
    exact hasP (fstP ((Primrec.const i).cond (sndP (sndP a)) (fstP (sndP a))))
      (fstP (sndP (sndP (sndP ((Primrec.const i).cond (sndP (sndP hx)) (fstP (sndP hx)))))))

def checkD (a : Pair J true) (i : Bool) := pairD (started i) (watching a i) false

theorem check_exact (a : Pair J true) (adj : color J a.high = color J a.low + 1) :
    Computes (checkD a i) (files al u v) (recordId al)
      J ((evidenceSystem (views al v)).correct i) := by
  let d := v i
  let B := matrixTest (same al) d.bits
  let b := fun s : Record al v => s.2 i
  let row := unpackRow ∘ b
  let F := traceTest B Prod.fst row a
  let init := fun s : Record al v => (row s d.start).1
  have h : Computes (started i) (files al u v) (recordId al (v := v)) J
      (fun t => init (t [])) := by
    refine ⟨Unit,letter_test J init,(),fun _ => 0,⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => List.mem_cons_self,rfl,?_⟩,fun t =>
      one_step (run_bound (letter_test J init) t) ([],())⟩
    intro q s p
    simp only [started,read_record,pick_files]
    exact active_id _ _
  have k : Computes (watching a i) (files al u v) (recordId al (v := v)) J (Accept F none) := by
    refine ⟨_,F,none,wId,⟨watch_inj,?_,rfl,?_⟩,fun _ => Iff.rfl⟩
    · rintro (_|⟨q,k⟩)
      · exact List.mem_cons_self
      · simp only [watching,pick_files]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(q.val,k.val),
          (mem_cross _ _ _).mpr ⟨List.mem_range.mpr q.isLt,List.mem_range.mpr k.isLt⟩,rfl⟩)
    · intro r s p
      simp only [watching,pick_files,read_record]
      exact watch_step al d a Prod.fst b s r p
  exact (h.meet k).congr (fun _ => ⟨fun z =>
    check_trace (a := a) (B := B) (row := row) (letter := Prod.fst) adj z.1 z.2,
    fun z => ⟨z.1,build_trace z⟩⟩)

def unionD : Device RawTriple := pullD sourceD Prod.fst .fst

theorem union_exact (e : u.band = J) :
    Computes unionD (files al u v) (letterId al) J (language al u) := by
  subst J
  have h := raw_exact al u
  exact ⟨_,_,u.start,Fin.val,⟨h.injective,h.mem,h.init,h.delta⟩,fun _ => Iff.rfl⟩

def slotId (al : Listing A) {v : Twins A} : Bit A (Record al v) → ℕ
  | .inl z => code ((0,letterId al z) : ℕ × ℕ)
  | .inr (j,z) => code ((if j then 2 else 1,recordId al z) : ℕ × ℕ)

theorem slot_inj : Function.Injective (slotId al (v := v)) := by
  rintro (r|⟨(_|_),r⟩) (s|⟨(_|_),s⟩) <;>
    simp [slotId,code_inj.eq_iff,(letter_inj al).eq_iff,(record_inj al v).eq_iff]

def ix (j : Bool) (z : ℕ) := code ((bif j then 2 else 1,z) : ℕ × ℕ)
def ax (z : ℕ) := code ((0,z) : ℕ × ℕ)
def slotsN (al : Listing A) (x : RawTriple) :=
  (alphabet al).map ax ++ (cross [false,true] (records al x)).map (fun z => ix z.1 z.2)

theorem slots_rec (al : Listing A) : Primrec (slotsN al) := by
  change Primrec (fun x => slotsN al x)
  unfold slotsN ix
  exact appendP (.const _) (mapP (crossP (.const _) (records_rec al)) (by routine))

abbrev marks (al : Listing A) (v : Twins A) := bitList al (evidenceList al (views al v))

theorem slots_eq : slotsN al (files al u v) = (marks al v).states.map (slotId al) := by
  rw [slotsN,records_eq,← List.map_id (l := [false,true]),← map_cross id (recordId al)]
  simp only [marks,bitList,listSum,listPair,listBool,List.map_append,List.map_map,alphabet]
  apply congrArg₂ List.append
  · rfl
  · apply congrArg (fun f => List.map f _)
    funext z
    rcases z with ⟨(_|_),z⟩ <;> rfl

end Uniform
end Effective
end Index
