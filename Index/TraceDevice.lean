module
public import Index.EvidenceNumbers
@[expose] public section
namespace Index
namespace Effective
namespace Uniform
open Compile
open scoped Classical
set_option maxHeartbeats 1000000
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {A Q H : Type} {J K : Band}

def testAll (r : Raw) (f : ℕ → Bool) := (List.range r.1).all f
def colorsAll (r : Raw) (f : ℕ → Bool) := (List.range r.2.2.1).all f
def keysAll (r : Raw) (f : Key → Bool) := (keys r).all f
def imp (b c : Bool) := !b || c

theorem imp_true (b c : Bool) : imp b c = true ↔ (b = true → c = true) := by
  cases b <;> simp [imp]

variable (al : Listing A) (d : FiniteTest A)

theorem test_all (f : ℕ → Bool) :
    testAll (rawOf al d) f = true ↔ ∀ q : Fin d.count, f q.val = true := by
  simp only [testAll,rawOf,trialData,List.all_eq_true,List.mem_range]
  exact ⟨fun h q => h _ q.isLt,fun h q e => h ⟨q,e⟩⟩

theorem colors_all (f : ℕ → Bool) :
    colorsAll (rawOf al d) f = true ↔ ∀ k : Color d.band, f k.val = true := by
  simp only [colorsAll,rawOf,trialData,List.all_eq_true,List.mem_range]
  exact ⟨fun h q => h _ q.isLt,fun h q e => h ⟨q,e⟩⟩

theorem keys_all (f : Key → Bool) :
    keysAll (rawOf al d) f = true ↔ ∀ z : Atom d.band (Fin d.count), f (key z) = true := by
  simp [keysAll,keys_eq,(atoms d.band d.count).all]

def watchN (q k : ℕ) := code (q,k)+1

def wId {n : ℕ} : Watch K (Fin n) → ℕ
  | none => 0
  | some (q,k) => watchN q.val k.val

theorem watch_inj {n : ℕ} : Function.Injective (@wId K n) := by
  rintro (_|⟨q,k⟩) (_|⟨s,l⟩) <;> simp [wId,watchN,code_inj.eq_iff,Fin.val_inj]

def watchStep (a : Pair J true) (r : Raw) (u : ℕ) (f : ℕ × AdviceCode) (p : Answers) :=
  let v := f.2
  let live := fun q => v.1.contains q
  let arc := fun q z => v.2.contains (q,z)
  imp (decide (u = 0))
    (testAll r (fun q => imp (live q) (rawStep r q f.1 (arc q))) &&
    ((p (false,0,a.low.val) && p (true,0,a.low.val)) &&
     testAll r (fun q => imp (live q) (keysAll r fun z =>
        imp (arc q z) (p (z.1,watchN z.2.1 z.2.2,a.low.val)))))) &&
  (testAll r (fun q => colorsAll r fun k =>
    imp (decide (u = 0) || decide (u = watchN q k))
      (imp (decide (EvenP (r.2.1 + k) = false))
       (imp (live q) (keysAll r fun z => imp (arc q z)
         (imp (decide (r.2.1 + z.2.2 ≤ r.2.1 + k))
          (p (z.1,watchN z.2.1 k,bif decide (r.2.1 + z.2.2 = r.2.1 + k)
            then a.high.val else a.low.val))))))) &&
   testAll r (fun q => colorsAll r fun k => imp (decide (u = watchN q k)) (live q)))

theorem watch_step (a : Pair J true) {D : Type} (letter : D → A)
    (bits : D → BitsRow d.band (Fin d.count)) (s : D) (u : Watch d.band (Fin d.count)) (p : Answers) :
    watchStep a (rawOf al d) (wId u) (letterId al (letter s),adviceId (bits s)) p = true ↔
      (traceTest (matrixTest (same al) d.bits) letter (unpackRow ∘ bits) a).delta u s
        (fun z => p (exitKey wId z) = true) := by
  have step (q : Fin d.count) : rawStep (rawOf al d) q.val (letterId al (letter s))
      (fun z => (adviceId (bits s)).2.contains (q.val,z)) = true ↔
      (matrixTest (same al) d.bits).delta q (letter s) (fun z => (bits s).2 (q,z) = true) := by
    have h := (raw_exact al d).delta q (letter s)
      (fun z => (adviceId (bits s)).2.contains (q.val,z))
    change rawStep _ _ _ _ = true ↔ (matrixTest _ _).delta _ _
      (fun z => (adviceId (bits s)).2.contains (q.val,key z) = true) at h
    simp only [arc_id] at h
    exact h
  have z : wId u = 0 ↔ u = none := watch_inj.eq_iff (b := none)
  have eq (q : Fin d.count) (k : Color d.band) :
      wId u = watchN q.val k.val ↔ u = some (q,k) := watch_inj.eq_iff (b := some (q,k))
  simp only [watchStep,Bool.and_eq_true,Bool.or_eq_true,imp_true,test_all,colors_all,keys_all,
    decide_eq_true_eq,z,eq,active_id,arc_id,step,traceTest,localRule,unpackRow,
    Function.comp_apply,exitKey,Bool.forall_bool]
  simp only [wId,key,marked,color,rawOf,trialData]
  congr! 12 with q k _ _ _ _ z
  all_goals simp [Bool.cond_eq_ite, apply_ite Fin.val]

def readFile (i : Bool) (n : ℕ) :=
  let z : File := unpackN n
  (z.1,bif i then z.2.2 else z.2.1)

def pickRaw (i : Bool) (x : RawTriple) := bif i then x.2.2 else x.2.1

def watching (a : Pair J true) (i : Bool) : Device RawTriple where
  states x := let r := pickRaw i x
              0 :: (cross (List.range r.1) (List.range r.2.2.1)).map (fun t => watchN t.1 t.2)
  start _ := 0
  step x q l := watchStep a (pickRaw i x) q (readFile i l)
  enum := by unfold pickRaw watchN; dsimp only; routine
  init := .const _
  computeStep := by
    intro Y _ x q l p hx hq hl hp
    have main : Primrec (fun z : Y × Raw × ℕ × ℕ × AdviceCode =>
        watchStep a z.2.1 z.2.2.1 z.2.2.2 (p z.1)) := by
      unfold watchStep testAll keysAll keys colorsAll imp rawStep EvenP watchN
      dsimp only
      repeat' first | program_step | apply hp.comp | apply codeP
    exact main.comp (Primrec.id.pair (((show Primrec (pickRaw i) by
      change Primrec (fun z => pickRaw i z); unfold pickRaw; program).comp hx).pair
      (hq.pair ((show Primrec (readFile i) by
        change Primrec (fun z => readFile i z); unfold readFile; dsimp only; routine).comp hl))))

end Uniform
end Effective
end Index
