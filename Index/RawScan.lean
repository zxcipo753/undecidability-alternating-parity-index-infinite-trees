module
public import Index.HubChoice
public import Index.ReadDisplay
@[expose] public section
namespace Index
namespace SerialProof
open scoped Classical
open Cost Compile
set_option maxHeartbeats 1500000
variable {J : Band} {X A I Q Z : Type} {e : Edges X} {l : X → Letter J} {x : X}

def packet (e : Edges X) (l : X → Letter J) (o : List I) (x : X) (s : I → Prop) :=
  ∃ y, e true x y ∧ profiles e l o y s

theorem packet_some (m : FullEdges e) (l : X → Letter J) (o : List I) (x : X) :
    ∃ s, packet e l o x s := by
  obtain ⟨y,r⟩ := m x true
  obtain ⟨s,h⟩ := profile_some m l o y
  exact ⟨_,y,r,h⟩

abbrev ScanState (o : List I) (Z : Type) := (Z → Prop) ⊕ LampState o
def rawMode (b : Bool) (o : List I) : Mode J (ScanState o Z) := fun a =>
  match a.2.1 with
  | .inl _ => b
  | .inr r => lampMode b o (a.1,r,a.2.2)

def opportunity (B : Scan (I → Prop) Z) (s : Z → Prop) (V : (Z → Prop) → Prop) :
    Question I := fun D => ∃ u, (∀ q, u q → advance B s D q) ∧ V u

def rawScan (J : Band) (o : List I) (B : Scan (I → Prop) Z) :
    Machine J (ScanState o Z) where
  delta q a P := match q with
    | .inr k => (lampTest J o).delta k a (fun z => P (z.1,.inr z.2.1,z.2.2))
    | .inl s => if a.1 then
        ∃ V : (Z → Prop) → Prop, (∀ u, V u → P (false,.inl u,base J)) ∧
          P (true,.inr (some (0,opportunity B s V)),base J)
      else finish B s []
  mono q a _ _ h := by
    cases q
    · dsimp only; split
      · exact fun ⟨V,r,t⟩ => ⟨V,fun _ w => h _ (r _ w),h _ t⟩
      · exact id
    · exact (lampTest J o).mono _ _ _ _ (fun _ => h _)

def scanAt (b : Bool) (o : List I) (B : Scan (I → Prop) Z) (e : Edges X)
    (l : X → Letter J) (s : Z → Prop) (x : X) :=
  Win (mixed e l (rawScan J o B) (rawMode b o)) true (x,.inl s)

def upward (B : Scan (I → Prop) Z) :=
  ∀ s t : I → Prop, (∀ i, s i → t i) → ∀ q r, B.next q s r → B.next q t r

theorem scan_lamp (b : Bool) (o : List I) (B : Scan (I → Prop) Z) (e : Edges X)
    (l : X → Letter J) (x : X) (R : Question I) (h : rising R) :
    realize b e true x (fun y => Win (mixed e l (rawScan J o B) (rawMode b o))
      true (y,.inr (some (0,R)))) ↔ gather b (packet e l o x) R := by
  have g (y : X) :
      Win (mixed e l (rawScan J o B) (rawMode b o)) true (y,.inr (some (0,R))) ↔
      gather b (profiles e l o y) R :=
    (embed (H := mixed e l (rawScan J o B) (rawMode b o)) (mixed_bound e l (lampTest J o) (lampMode b o))
      (fun z => (z.1,.inr z.2)) (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)
      (fun _ _ => Iff.rfl) (y,some (0,R))).trans (lamp_exact b o e l y 0 R h)
  simp only [realize,g]
  cases b <;> simp [gather,packet] <;> tauto

theorem gather_mono {S P R : A → Prop} {b : Bool} (g : ∀ a, S a → P a → R a) :
    gather b S P → gather b S R := by
  cases b
  · exact fun v a s => g _ s (v _ s)
  · exact fun ⟨a,s,v⟩ => ⟨a,s,g _ s v⟩

theorem scan_more (b : Bool) (o : List I) (B : Scan (I → Prop) Z) (inc : upward B)
    (e : Edges X) (l : X → Letter J) (x : X) (s : Z → Prop) (a : (l x).1 = true) :
    scanAt b o B e l s x ↔ gather b (packet e l o x) (opportunity B s
      (fun u => realize b e false x (scanAt b o B e l u))) := by
  have g (V) : rising (opportunity B s V) := by
    rintro r t h ⟨u,v,w⟩
    refine ⟨u,fun q k => ?_,w⟩
    obtain ⟨p,d,f⟩ := v q k
    exact ⟨_,d,inc r t h _ _ f⟩
  rw [scanAt,one_step (mixed_bound _ _ _ _)]
  simp only [mixed,rawScan,a,ite_true]
  change (∃ V, (∀ u, V u → realize b e false x (scanAt b o B e l u)) ∧
    realize b e true x (fun y => Win (mixed e l (rawScan J o B) (rawMode b o))
      true (y,.inr (some (0,opportunity B s V))))) ↔ _
  simp only [scan_lamp _ _ _ _ _ _ _ (g _)]
  exact ⟨fun ⟨_,h,t⟩ => gather_mono (fun _ _ ⟨u,r,v⟩ => ⟨u,r,h _ v⟩) t,
    fun t => ⟨_,fun _ => id,t⟩⟩

inductive TapePath (e : Edges X) (l : X → Letter J) (o : List I) :
    X → List (I → Prop) → Prop where
  | stop {x : X} (a : (l x).1 = false) : TapePath e l o x []
  | more {x y : X} {d : I → Prop} {t : List (I → Prop)} (a : (l x).1 = true) (p : packet e l o x d)
      (r : e false x y) (w : TapePath e l o y t) : TapePath e l o x (d::t)

theorem path_fold (b : Bool) (o : List I) (P : List (I → Prop) → Prop) (a : (l x).1 = true) :
    gather b (TapePath e l o x) P ↔
      gather b (packet e l o x) (fun d => realize b e false x fun y =>
        gather b (TapePath e l o y) fun t => P (d::t)) := by
  cases b
  · exact ⟨fun h d p y r t w => h _ (.more a p r w),by
      intro h t w
      cases w with
      | stop j => exact (Bool.false_ne_true (j.symm.trans a)).elim
      | more _ p r w => exact h _ p _ r _ w⟩
  · constructor
    · rintro ⟨t,w,v⟩
      cases w with
      | stop j => exact (Bool.false_ne_true (j.symm.trans a)).elim
      | more _ p r w => exact ⟨_,p,_,r,_,w,v⟩
    · rintro ⟨_,p,_,r,_,w,v⟩
      exact ⟨_,.more a p r w,v⟩

theorem word_induction [Listable A] (m : FullEdges e)
    (h : ∀ t, Resolution e x t → ∃ d : Display A, WordView (l ∘ t) d)
    (P : X → Prop) (z : ∀ y, (l y).1 = false → P y)
    (w : ∀ y, (l y).1 = true → (∀ v, e false y v → P v) → P y) : P x := by
  have step (y : X) (i : Bool) : ∃ v, e i y v ∧
      (i = false → ¬P y → (l y).1 = true → ¬P v) := by
    by_cases k : i = false ∧ ¬P y ∧ (l y).1 = true
    · obtain ⟨rfl,g,a⟩ := k
      have no : ¬∀ v, e false y v → P v := fun f => g (w y a f)
      push Not at no
      obtain ⟨v,r,n⟩ := no
      exact ⟨v,r,fun _ _ _ => n⟩
    obtain ⟨v,r⟩ := m y i
    exact ⟨v,r,fun d b c => (k ⟨d,b,c⟩).elim⟩
  choose f p q using step
  let t := sprout x (fun _ => f)
  obtain ⟨d,r⟩ := h t ⟨rfl,fun _ _ => p _ _⟩
  have aux {u : Board J} {s : Display A} (v : WordView u s) :
      ∀ a, u = subtree (l ∘ t) a → P (t a) := by
    induction v with
    | stop j => rintro a rfl; exact z _ j
    | more j _ ih =>
      rintro a rfl
      by_contra n
      exact q (t a) false rfl n j (ih (false::a) (descend_twice _ _ _))
  exact aux r [] (by funext y; simp [subtree])

theorem raw_scan_exact [Listable A] (m : FullEdges e)
    (h : ∀ t, Resolution e x t → ∃ d : Display A, WordView (l ∘ t) d)
    (b : Bool) (o : List I) (B : Scan (I → Prop) Z) (inc : upward B) (s : Z → Prop) :
    scanAt b o B e l s x ↔ gather b (TapePath e l o x) (finish B s) := by
  revert s
  apply word_induction m h
  · intro y a s
    rw [scanAt,one_step (mixed_bound _ _ _ _)]
    simp only [mixed,rawScan,a,Bool.false_eq_true,ite_false]
    have stop (t) : TapePath e l o y t ↔ t = [] := by
      constructor
      · intro v
        cases v with
        | stop => rfl
        | more k => simp [a] at k
      · rintro rfl; exact .stop a
    cases b <;> simp [gather,stop]
  · intro y a ih s
    rw [scan_more _ _ _ inc _ _ _ _ a,path_fold _ _ _ a]
    refine iff_of_eq (congrArg (gather b (packet e l o y)) (funext fun d => propext ?_))
    constructor
    · rintro ⟨u,g,p⟩
      exact realize_mono (fun v r z => gather_mono (fun t _ => finish_sub B g t)
        ((ih v r u).mp z)) p
    · exact fun p => ⟨_,fun _ => id,realize_mono (fun v r => (ih v r _).mpr) p⟩

theorem tape_real [Listable A] (m : FullEdges e) {d : Display A}
    (p : TapePath e l (places (Sym A)) x d) :
    ∃ t, Resolution e x t ∧ WordView (l ∘ t) d := by
  induction p with
  | @stop x a =>
    obtain ⟨t,r⟩ := pick_tree m x
    exact ⟨_,r,.stop (by simp only [Function.comp_apply,r.1]; exact a)⟩
  | @more x y D t a p r _ ih =>
    obtain ⟨z,f,g⟩ := p
    obtain ⟨s,b,w⟩ := ih
    obtain ⟨v,k,c⟩ := profile_real m g
    have j := res_join (x := x) (s := s) (t := v) (by rwa [b.1]) (by rwa [k.1])
      (b.1.symm ▸ b) (k.1.symm ▸ k) (e := e)
    have eq (i : Bool) : subtree (l ∘ joinAt x s v) [i] = l ∘ (if i then v else s) :=
      congrArg (l ∘ ·) (join_children x s v i)
    have d : (fun i => W (probe i (places (Sym A)) (subtree (l ∘ joinAt x s v) [true]))) = D :=
      funext fun i => propext (by rw [eq,ite_eq_left rfl]; exact c i (mem_places _))
    exact ⟨_,j,by rw [← d]; exact .more a (by rw [eq,ite_eq_right Bool.false_ne_true]; exact w)⟩

end SerialProof
end Index
