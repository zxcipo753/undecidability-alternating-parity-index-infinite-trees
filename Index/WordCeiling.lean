module
public import Index.WordProjection
@[expose] public section
namespace Index
namespace LinearFrame
open scoped Classical
open PrefixTopology SerialProof
set_option maxHeartbeats 1200000
variable {J : Band} {A Q X V : Type}

def allowed (s : Option (Color J)) (i : Color J) (r : Option (Color J)) :=
  (s ≠ none → r = s) ∧ ∀ c, r = some c → i ≤ c ∧ EvenP (color J c) = true

def hi : Color buchiBand := ⟨1,by decide⟩

def reward (r : Option (Color J)) (i : Color J) : Color buchiBand :=
  if r = some i then hi else base buchiBand

theorem reward_good (k : ℕ → Color J) (s : ℕ → Option (Color J)) :
    Good true (fun i => color buchiBand (reward (s (i+1)) (k i))) ↔
      Often (fun i => s (i+1) = some (k i)) := by
  have r : RoundColors (base buchiBand) hi := ⟨by decide,.inr ⟨by decide,by decide⟩⟩
  rw [round_good r (fun i => by unfold reward; split <;> simp)]
  have ne : color buchiBand (base buchiBand) ≠ color buchiBand hi := by decide
  unfold Often
  simp only [reward,apply_ite (color buchiBand),ite_eq_iff,ne,and_false,or_false,and_true]

theorem choose_ceiling (k : ℕ → Color J) :
    Good true (fun i => color J (k i)) ↔
      ∃ s : ℕ → Option (Color J), s 0 = none ∧ (∀ i, allowed (J := J) (s i) (k i) (s (i+1))) ∧
        Good true (fun i => color buchiBand (reward (s (i+1)) (k i))) := by
  constructor
  · rintro ⟨a,⟨⟨n,h⟩,g⟩,e⟩
    obtain ⟨j,_,rfl⟩ := g 0
    let s := fun i => if n < i then some (k j) else none
    refine ⟨s,by simp [s],fun i => ⟨?_,?_⟩,(reward_good _ _).mpr ?_⟩
    · intro m
      have l : n < i := by by_contra v; simp [s,v] at m
      simp [s,l,show n < i+1 by omega]
    · intro c v
      have l : n ≤ i := by by_contra b; simp [s,show ¬ n < i+1 by omega] at v
      have eq : k j = c := by simpa [s,show n < i+1 by omega] using v
      subst c
      exact ⟨Nat.le_of_add_le_add_left (h i l),e⟩
    · intro i
      obtain ⟨l,t,p⟩ := g (max n i)
      have y : k l = k j := Fin.ext (Nat.add_left_cancel p)
      exact ⟨l,by omega,by simp [s,show n < l+1 by omega,y]⟩
  · rintro ⟨s,_,h,y⟩
    have g := (reward_good _ _).mp y
    obtain ⟨n,_,b⟩ := g 0
    have fixed (i : ℕ) (m : n ≤ i) : s (i+1) = some (k n) := by
      induction i, m using Nat.le_induction with
      | base => exact b
      | succ i _ ih => exact ((h (i+1)).1 (by simp [ih])).trans ih
    refine ⟨_,⟨⟨n,fun i m => Nat.add_le_add_left ((h i).2 _ (fixed i m)).1 _⟩,?_⟩,
      ((h n).2 _ b).2⟩
    intro i
    obtain ⟨j,l,e⟩ := g (max n i)
    exact ⟨j,by omega,congrArg (color J) (Option.some.inj (e.symm.trans (fixed j (by omega))))⟩

def lowerTable (D : WordTable J A Q) (R : A → A → Prop) :
    NPTA buchiBand A (Q × Option (Color J)) :=
  fun s x k f => ∃ a i, R a x ∧ D s.1 a i (f false).1 ∧
    allowed (J := J) s.2 i (f false).2 ∧ k = reward (f false).2 i ∧ f true = f false

theorem lower_order (D : WordTable J A Q) {R : A → A → Prop}
    (trans : ∀ a b c, R a b → R b c → R a c) : OrderedTest R (nondetTest (lowerTable D R)) := by
  rintro _ _ _ m _ ⟨k,f,⟨a,i,r,l⟩,w⟩
  exact ⟨k,f,⟨a,i,trans _ _ _ r m,l⟩,w⟩

def levels (w : ℕ → A) : Tree A := fun u => w u.length

theorem lower_table (D : WordTable J A Q) (R : A → A → Prop) (q : Q) (w : ℕ → A) :
    NRun (lowerTable D R) (q,none) (levels w) ↔
      ∃ z, (∀ i, R (z i) (w i)) ∧ reads D q z := by
  constructor
  · rintro ⟨s,k,g,h,y⟩
    let p := fun i => (s (spineAt i)).2
    have v := fun i => h (spineAt i)
    unfold lowerTable levels at v
    simp only [spine_length] at v
    choose a c l b d e _ using v
    refine ⟨a,l,fun i => (s (spineAt i)).1,c,congrArg Prod.fst g,b,
      (choose_ceiling c).mpr ⟨p,congrArg Prod.snd g,d,?_⟩⟩
    have u := y spineAt (fun _ => ⟨false,rfl⟩)
    simp only [e] at u
    exact u
  · rintro ⟨z,l,s,k,g,b,h⟩
    obtain ⟨p,r,d,m⟩ := (choose_ceiling k).mp h
    let c := fun i => reward (p (i+1)) (k i)
    refine ⟨levels (fun i => (s i,p i)),levels c,Prod.ext g r,
      fun u => ⟨_,_,l u.length,b u.length,d u.length,rfl,rfl⟩,fun x j => ?_⟩
    have len (i : ℕ) : (x i).length = (x 0).length + i := by
      induction i with
      | zero => rfl
      | succ i ih =>
        obtain ⟨a,e⟩ := j i
        rw [e,List.length_cons,ih,Nat.add_assoc]
    have eq : (fun i => levels c (x i)) = fun i => c ((x 0).length + i) :=
      funext fun i => congrArg c (len i)
    rw [show (fun i => color buchiBand (levels c (x i))) = _ from
      congrArg (fun f i => color buchiBand (f i)) eq]
    exact (good_tail _).mpr m

end LinearFrame
end Index
