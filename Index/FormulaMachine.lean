module
public import Index.MuDecoding
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

-- A bounded depth recursion with a finite, data-dependent list of recursive calls.
variable {P T U : Type} [Primcodable P] [Primcodable T] [Primcodable U]

def descend (seed : U) (ask : P → T → List T) (step : P → T → List U → U)
    (p : P) : ℕ → T → U
  | 0,_ => seed
  | n+1,t => step p t ((ask p t).map (descend seed ask step p n))

theorem descend_rec (seed : U) {ask : P → T → List T} {step : P → T → List U → U}
    (a : Primrec₂ ask) (s : Primrec (fun z : P × T × List U => step z.1 z.2.1 z.2.2)) :
    Primrec (fun z : P × ℕ × T => descend seed ask step z.1 z.2.1 z.2.2) := by
  let f := fun p (t : ℕ × T) => descend seed ask step p t.1 t.2
  let c := fun p (t : ℕ × T) =>
    bif decide (t.1 = 0) then [] else (ask p t.2).map (fun u => (t.1-1,u))
  let g := fun p (z : (ℕ × T) × List U) =>
    some (bif decide (z.1.1 = 0) then seed else step p z.1.2 z.2)
  have pc : Primrec₂ c := by
    unfold Primrec₂ c
    program
    exact a.comp .fst (sndP .snd)
  have pg : Primrec₂ g := by
    unfold Primrec₂ g
    program
    exact s.comp (Primrec.fst.pair ((sndP (fstP .snd)).pair (sndP .snd)))
  have pf : Primrec₂ f := by
    apply Primrec.nat_omega_rec f (m := fun _ t => t.1) (Primrec.fst.comp .snd).to₂ pc pg
    · rintro p ⟨_|n,t⟩ u h
      · simp [c] at h
      · simp [c] at h
        obtain ⟨_,_,rfl⟩ := h
        exact Nat.lt_succ_self _
    · rintro p ⟨_|n,t⟩
      · rfl
      · simp [f,g,c,descend,Function.comp_def]
  exact pf.comp .fst .snd

abbrev NodesN := List ℕ
abbrev EdgeN := List (ℕ × ℕ)
-- Worlds, pairs (atom index,world) satisfying the atom, and the relations
-- used for existential and universal steps. Both relations can coincide.
abbrev Model := ℕ × EdgeN × EdgeN × EdgeN
abbrev Query := ℕ × List NodesN
abbrev Token := ℕ × ℕ × ℕ

def requests (m : Model) (q : Query) : List Query :=
  let t : Token := unpackN q.1
  bif decide (t.1 = 6) then
    (subsets (List.range m.1)).map (fun u => (t.2.2,u::q.2))
  else [(t.2.1,q.2),(t.2.2,q.2)]

def associate (l r : List NodesN) := l.map fun v => (v,r[l.idxOf v]?.getD [])

def fixedCheck (b : Bool) (n : ℕ) (r : List NodesN) (x : ℕ) :=
  let l := List.range n
  let z := associate (subsets l) r
  bif b then z.any fun v =>
    v.1.contains x && l.all (fun y => !v.1.contains y || v.2.contains y)
  else z.all fun v =>
    !(l.all (fun y => !v.2.contains y || v.1.contains y)) || v.1.contains x

def answer (lo : ℕ) (m : Model) (q : Query) (r : List NodesN) : NodesN :=
  let t : Token := unpackN q.1
  let l := List.range m.1
  let u := r[0]?.getD []
  let v := r[1]?.getD []
  l.filter fun x =>
    bif decide (t.1 = 0) then m.2.1.contains (t.2.1,x)
    else bif decide (t.1 = 1) then (q.2[t.2.1]?.getD []).contains x
    else bif decide (t.1 = 2) then u.contains x && v.contains x
    else bif decide (t.1 = 3) then u.contains x || v.contains x
    else bif decide (t.1 = 4) then l.any (fun y => m.2.2.1.contains (x,y) && u.contains y)
    else bif decide (t.1 = 5) then l.all (fun y => !m.2.2.2.contains (x,y) || u.contains y)
    else fixedCheck (EvenP (lo + t.2.1)) m.1 r x

def query (lo : ℕ) := descend [] requests (answer lo)

theorem subset_index : Primrec₂ (fun (s : List NodesN) (c : NodesN) => s.idxOf c) := by
  apply (Primrec.list_idxOf (α := NodesN)).swap.of_eq
  intro s c
  induction s with
  | nil => rfl
  | cons a l ih =>
    unfold Function.swap at *
    simp only [List.idxOf_cons,ih]
    split <;> split <;> simp_all

theorem query_rec (lo : ℕ) :
    Primrec (fun z : Model × ℕ × Query => query lo z.1 z.2.1 z.2.2) := by
  apply descend_rec
  · unfold Primrec₂ requests
    dsimp only
    routine
  · have fc : Primrec (fun z : Bool × ℕ × List NodesN × ℕ =>
        fixedCheck z.1 z.2.1 z.2.2.1 z.2.2.2) := by
      unfold fixedCheck associate
      dsimp only
      program
      all_goals exact subset_index.comp (by program) .snd
    unfold answer
    dsimp only
    apply filterP
    · program
    routine
    exact fc.comp (Primrec.pair (show Primrec (fun x : (Model × Query × List NodesN) × ℕ =>
      EvenP (lo + (unpackN (T := Token) x.1.2.1.1).2.1)) by unfold EvenP; routine)
      ((fstP (fstP .fst)).pair ((sndP (sndP .fst)).pair .snd)))

def realizes (n : ℕ) (u : NodesN) : Preds (Fin n) := fun x => x.val ∈ u

theorem all_subsets (n : ℕ) (p : Preds (Fin n)) :
    ∃ u ∈ subsets (List.range n), realizes n u = p := by
  let f := fun i : ℕ => decide (∃ x : Fin n, x.val = i ∧ p x)
  refine ⟨_,mem_subsets (List.range n) f,?_⟩
  funext x
  simp [realizes,f,x.isLt,Fin.val_inj]

theorem zip_values (l : List NodesN) (f : NodesN → NodesN) :
    associate l (l.map f) = l.map (fun x => (x,f x)) := by
  apply List.map_congr_left
  intro x h
  simp [List.getElem?_map,List.getElem?_idxOf h]

theorem every (n : ℕ) (p : ℕ → Prop) :
    (∀ i ∈ List.range n, p i) ↔ ∀ i : Fin n, p i.val :=
  ⟨fun h i => h _ (List.mem_range.mpr i.isLt),fun h i a => h ⟨i,List.mem_range.mp a⟩⟩

theorem some_point (n : ℕ) (p : ℕ → Prop) :
    (∃ i ∈ List.range n, p i) ↔ ∃ i : Fin n, p i.val :=
  ⟨fun ⟨i,h,v⟩ => ⟨⟨i,List.mem_range.mp h⟩,v⟩,fun ⟨i,h⟩ => ⟨_,List.mem_range.mpr i.isLt,h⟩⟩

theorem fixed_exact (b : Bool) (n : ℕ) (f : Preds (Fin n) →o Preds (Fin n))
    (g : NodesN → NodesN) (h : ∀ u, realizes n (g u) = f (realizes n u)) (x : Fin n) :
    fixedCheck b n ((subsets (List.range n)).map g) x.val = true ↔ muFix b f x := by
  have test (u v : NodesN) :
      ((List.range n).all (fun y => !u.contains y || v.contains y)) = true ↔
        realizes n u ≤ realizes n v := by
    simp only [List.all_eq_true,every,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      List.contains_iff_mem,or_iff_not_imp_left,not_not]
    rfl
  cases b
  · simp only [fixedCheck,zip_values,Bool.cond_false,List.all_map,List.all_eq_true,
      Function.comp_apply,Bool.or_eq_true,Bool.not_eq_true',← Bool.not_eq_true,test,h,
      List.contains_iff_mem,or_iff_not_imp_left,not_not]
    change (∀ u ∈ subsets (List.range n), f (realizes n u) ≤ realizes n u → realizes n u x) ↔ f.lfp x
    constructor
    · intro a
      obtain ⟨u,k,e⟩ := all_subsets n f.lfp
      have c := a u k
      rw [e,f.map_lfp] at c
      exact c le_rfl
    · exact fun a _ _ c => f.lfp_le c _ a
  · simp only [fixedCheck,zip_values,Bool.cond_true,List.any_map,List.any_eq_true,
      Function.comp_apply,Bool.and_eq_true,test,h,List.contains_iff_mem]
    change (∃ u ∈ subsets (List.range n), realizes n u x ∧ realizes n u ≤ f (realizes n u)) ↔ f.gfp x
    constructor
    · rintro ⟨u,_,a,c⟩
      exact f.le_gfp c _ a
    · intro a
      obtain ⟨u,k,e⟩ := all_subsets n f.gfp
      exact ⟨u,k,by rw [e]; exact a,by rw [e,f.map_gfp]⟩

end SyntaxCode
end Index
