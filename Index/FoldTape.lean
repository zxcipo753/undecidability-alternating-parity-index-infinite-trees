module
public import Index.LongOutput
@[expose] public section
namespace Index
open Turing
variable {G Q : Type} [Inhabited G] [Inhabited Q]

abbrev Sheet (G : Type) := Bool × G × G

def origin (i : ℕ) : Bool := decide (i = 0)

def face : ℤ → Bool
  | .ofNat _ => true
  | .negSucc _ => false

def distance : ℤ → ℕ
  | .ofNat n => n
  | .negSucc n => n

def folded (p : ℤ) (T : Turing.Tape G) (i : ℕ) : Sheet G :=
  (origin i,T.nth (i-p),T.nth (Int.negSucc i-p))

def scanSheet (b : Bool) (x : Sheet G) : G := if b then x.2.1 else x.2.2

theorem scanned (p : ℤ) (T : Turing.Tape G) :
    scanSheet (face p) (folded p T (distance p)) = T.head := by
  cases p <;> simp [scanSheet,face,folded,distance]

def putSheet (b : Bool) (x : Sheet G) (v : G) : Sheet G :=
  if b then (x.1,v,x.2.2) else (x.1,x.2.1,v)

theorem fold_write (p : ℤ) (T : Turing.Tape G) (v : G) :
    (fun i => if i = distance p then putSheet (face p) (folded p T i) v else folded p T i) =
      folded p (T.write v) := by
  funext i
  cases p with
  | ofNat n =>
    by_cases h : i = n
    · subst i; simp [folded,distance,face,putSheet,Tape.write_nth,sub_eq_zero]; rfl
    · simp [folded,distance,h,Tape.write_nth,sub_eq_zero]
  | negSucc n =>
    by_cases h : i = n
    · subst i; simp [folded,distance,face,putSheet,Tape.write_nth,sub_eq_zero]; rfl
    · simp [folded,distance,h,Tape.write_nth,sub_eq_zero]

def displace (p : ℤ) : Dir → ℤ
  | .left => p - 1
  | .right => p + 1

theorem fold_move (p : ℤ) (T : Turing.Tape G) (d : Dir) :
    folded (displace p d) (T.move d) = folded p T := by
  funext i
  cases d <;> simp only [folded,displace,Tape.move_left_nth,Tape.move_right_nth] <;>
    congr 3 <;> omega

def travel (b o : Bool) (d : Dir) : Bool × Option Bool :=
  match b,d with
  | true,.right => (true,some true)
  | false,.left => (false,some true)
  | _,_ => if o then (!b,none) else (b,some false)

theorem travel_exact (p : ℤ) (d : Dir) :
    let z := travel (face p) (origin (distance p)) d
    z.1 = face (displace p d) ∧ moveHead (distance p) z.2 = distance (displace p d) := by
  cases p with
  | ofNat n =>
    cases n with
    | zero => cases d <;> exact ⟨rfl,rfl⟩
    | succ n =>
      cases d with
      | left =>
        dsimp only [displace]
        rw [show Int.ofNat (n+1)-1 = Int.ofNat n by simp only [Int.ofNat_eq_natCast]; omega]
        exact ⟨rfl,rfl⟩
      | right => exact ⟨rfl,rfl⟩
  | negSucc n => cases n <;> cases d <;> exact ⟨rfl,rfl⟩

variable {M : TM0.Machine G Q} {S : Finset Q}

def actFold (b : Bool) (x : Sheet G) (r : S) :
    TM0.Stmt G → (Bool × ↥S) × Sheet G × Option Bool
  | .move d => let z := travel b x.1 d; ((z.1,r),x,z.2)
  | .write v => ((b,r),putSheet b x v,none)

def foldRule (h : TM0.Supports M S) (q : Bool × ↥S) (x : Sheet G) :
    Option ((Bool × ↥S) × Sheet G × Option Bool) :=
  (M q.2.val (scanSheet q.1 x)).pmap
    (p := fun z => M q.2.val (scanSheet q.1 x) = some z)
    (fun z m => actFold q.1 x ⟨z.1,h.2 m q.2.property⟩ z.2)
    (fun _ m => m)

def foldedConfig (p : ℤ) (c : TM0.Cfg G Q) (m : c.q ∈ S) : Config (Bool × ↥S) (Sheet G) :=
  ⟨(face p,⟨c.q,m⟩),distance p,folded p c.Tape⟩

def foldMachine (h : TM0.Supports M S) : MachineRule (Bool × ↥S) (Sheet G) :=
  ⟨(true,⟨default,h.1⟩),(false,default,default),foldRule h⟩

theorem fold_step (h : TM0.Supports M S) {c d : TM0.Cfg G Q} (m : c.q ∈ S)
    (e : TM0.step M c = some d) (p : ℤ) :
    ∃ (u : ℤ) (k : d.q ∈ S),
      stepConfig (foldMachine h) (foldedConfig p c m) = some (foldedConfig u d k) := by
  rcases c with ⟨q,T⟩
  obtain ⟨⟨r,a⟩,rule,rfl⟩ := Option.map_eq_some_iff.mp e
  have k : r ∈ S := h.2 rule m
  have hw : M q (scanSheet (face p) (folded p T (distance p))) = some (r,a) := by
    rwa [scanned]
  have act : foldRule h (face p,⟨q,m⟩) (folded p T (distance p)) =
      some (actFold (face p) (folded p T (distance p)) ⟨r,k⟩ a) :=
    Option.pmap_eq_some_iff.mpr ⟨(r,a),hw,hw,rfl⟩
  cases a with
  | write v =>
    refine ⟨p,k,?_⟩
    simp only [stepConfig,foldMachine,foldedConfig,act,Option.map_some,actFold,moveHead]
    congr 2
    exact (by
      have w := fold_write p T v
      funext i
      have z := congrFun w i
      by_cases b : i = distance p <;> simpa only [b,ite_true,ite_false] using z)
  | move d =>
    refine ⟨displace p d,k,?_⟩
    have z := travel_exact p d
    simp only [stepConfig,foldMachine,foldedConfig,act,Option.map_some,actFold,fold_move,
      show (folded p T (distance p)).1 = origin (distance p) from rfl,z.1,z.2]
    congr 2
    funext i
    by_cases b : i = distance p <;> simp [b]

theorem fold_stop (h : TM0.Supports M S) {c : TM0.Cfg G Q} (m : c.q ∈ S)
    (e : TM0.step M c = none) (p : ℤ) :
    stepConfig (foldMachine h) (foldedConfig p c m) = none := by
  cases c
  simp only [stepConfig,foldMachine,foldedConfig,foldRule,Option.map_eq_none_iff,
    Option.pmap_eq_none_iff,scanned]
  exact Option.map_eq_none_iff.mp e

end Index
