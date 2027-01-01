module
public import Index.FormulaMachine
@[expose] public section
namespace Index
namespace SyntaxCode
open Compile Effective Effective.Uniform
open scoped Classical
set_option maxHeartbeats 3000000
variable {J K : Band} {A V X I : Type}

variable {D : Type} {n : ℕ}

def relabel (d e : D) : {V : Type} → Mu J Unit A V → Mu J D A V
  | _, .atom f => .atom f
  | _, .var v => .var v
  | _, .conj p q => .conj (relabel d e p) (relabel d e q)
  | _, .disj p q => .disj (relabel d e p) (relabel d e q)
  | _, .dia _ p => .dia d (relabel d e p)
  | _, .box _ p => .box e (relabel d e p)
  | _, .bind c p => .bind c (relabel d e p)

theorem no_relabel (p : Mu J Unit A V) : relabel () () p = p := by
  induction p <;> simp_all [relabel]

def readsEnv (e : V → ℕ) (s : List NodesN) : Valuation V (Fin n) :=
  fun v => realizes n (s[e v]?.getD [])

theorem extend_reads (e : V → ℕ) (s : List NodesN) (u : NodesN) :
    readsEnv (n := n) (names e) (u::s) = extendEnv (readsEnv e s) (realizes n u) := by
  funext v
  cases v <;> rfl

theorem unpack_node (j a b : ℕ) : (unpackN (node j a b) : Token) = (j,a,b) :=
  unpack_code _

theorem query_step (lo : ℕ) (m : Model) (k : ℕ) (q : Query) :
    query lo m (k+1) q = answer lo m q ((requests m q).map (query lo m k)) := rfl

variable (al : Listing A) (R : A → A → Prop)

theorem truth (M : Frame D A (Fin n)) (d e : D) (a b c : EdgeN)
    (atoms : ∀ f (x : Fin n), (letterId (listBits al) f,x.val) ∈ a ↔ f (M.label x) = true)
    (dia : ∀ x y : Fin n, (x.val,y.val) ∈ b ↔ M.edge d x y)
    (box : ∀ x y : Fin n, (x.val,y.val) ∈ c ↔ M.edge e x y)
    (p : Mu J Unit A V) (v : V → ℕ) (s : List NodesN) (k : ℕ)
    (hk : (write al R v p).1 < k) :
    realizes n (query J.lo (n,a,b,c) k ((write al R v p).1,s)) =
      interp M (relabel d e p) (readsEnv v s) := by
  induction p generalizing k s with
  | atom f =>
    cases k with
    | zero => omega
    | succ k =>
      funext x
      apply propext
      simp [realizes,write,literal,leaf,query_step,answer,unpack_node,x.isLt,atoms]
      rfl
  | var i =>
    cases k with
    | zero => omega
    | succ k =>
      funext x
      apply propext
      simp [realizes,write,ref,query_step,answer,unpack_node,x.isLt]
      rfl
  | conj p q ih jh | disj p q ih jh =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [write,fork] at hk
      have h := node_size 2 (write al R v p).1 (write al R v q).1
      have g := node_size 3 (write al R v p).1 (write al R v q).1
      have i := ih v s k (by omega)
      have j := jh v s k (by omega)
      funext x
      apply propext
      simp [write,fork,query_step,answer,requests,unpack_node,realizes,x.isLt]
      first | exact and_congr (Iff.of_eq (congrFun i x)) (Iff.of_eq (congrFun j x))
            | exact or_congr (Iff.of_eq (congrFun i x)) (Iff.of_eq (congrFun j x))
  | dia _ p ih | box _ p ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [write,unary] at hk
      have h := node_size 4 (write al R v p).1 0
      have g := node_size 5 (write al R v p).1 0
      have i := ih v s k (by omega)
      funext x
      apply propext
      simp [write,unary,query_step,answer,requests,unpack_node,realizes,
        -List.mem_range,List.mem_range.mpr x.isLt,← Bool.not_eq_true]
      first
      | rw [some_point]
        exact exists_congr fun y => and_congr (dia x y) (Iff.of_eq (congrFun i y))
      | rw [every]
        exact forall_congr' fun y => (or_iff_not_imp_left.trans
          (imp_congr (not_not.trans (box x y)) (Iff.of_eq (congrFun i y))))
  | bind z p ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [write,capture] at hk
      have h := node_size 6 z.val (write al R (names v) p).1
      let f := bindMap (interp M (relabel d e p)) (readsEnv v s)
      let g := fun u => query J.lo (n,a,b,c) k ((write al R (names v) p).1,u::s)
      have step (u : NodesN) : realizes n (g u) = f (realizes n u) := by
        unfold g
        rw [ih _ _ k (by omega),extend_reads]
        rfl
      funext x
      apply propext
      simp [write,capture,query_step,answer,requests,unpack_node,realizes,x.isLt,List.map_map]
      exact fixed_exact (EvenP (color J z)) n f g step x

def evaluateAt (lo : ℕ) (m : Model) (k i : ℕ) :=
  (query lo m (k+1) (k,[])).contains i

theorem evaluate_rec (lo : ℕ) :
    Primrec (fun z : Model × ℕ × ℕ => evaluateAt lo z.1 z.2.1 z.2.2) :=
  hasP ((query_rec lo).comp (Primrec.fst.pair ((addP (fstP .snd) (.const 1)).pair
    ((fstP .snd).pair (.const []))))) (sndP .snd)

theorem evaluate_correct (M : Frame D A (Fin n)) (d e : D) (a b c : EdgeN)
    (atoms : ∀ f (x : Fin n), (letterId (listBits al) f,x.val) ∈ a ↔ f (M.label x) = true)
    (dia : ∀ x y : Fin n, (x.val,y.val) ∈ b ↔ M.edge d x y)
    (box : ∀ x y : Fin n, (x.val,y.val) ∈ c ↔ M.edge e x y)
    (p : Mu J Unit A Empty) (x : Fin n) :
    evaluateAt J.lo (n,a,b,c) (number al R p) x.val = true ↔
      interp M (relabel d e p) Empty.elim x := by
  rw [evaluateAt,List.contains_iff_mem]
  have eq : readsEnv (n := n) (Empty.elim : Empty → ℕ) [] = Empty.elim := by
    funext v; cases v
  rw [← eq]
  exact Iff.of_eq (congrFun (truth al R M d e a b c atoms dia box p Empty.elim []
    _ (Nat.lt_succ_self _)) x)

end SyntaxCode
end Index
