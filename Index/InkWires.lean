module
public import Index.InkList
@[expose] public section
namespace Index
namespace Cost
open scoped Classical
set_option maxHeartbeats 1300000
variable {J K G : Band} {X Y Q A : Type}

open Compile Effective Effective.Uniform

abbrev Base (K : Band) (X : Type) := Option (Letter K) ⊕ Sym X
variable (al : Listing (Ink K X)) (bl : Listing (Base K X)) (v : ℕ → Twins (Ink K X))
abbrev stream (n : ℕ) := files al (v n false) (v n)
abbrev proofList (n : ℕ) := evidenceList al (views al (v n))
abbrev sockets (n : ℕ) := bitList bl (proofList al v n)
abbrev Pin (n : ℕ) := Port K X (Record al (v n))
abbrev attest (n : ℕ) := evidenceSystem (views al (v n))
abbrev labelView (K : Band) := letterId (listPair (boards K) listBool)
abbrev Emits (L : ℕ → View K → Prop) := Family (stream al v) (labelView K) K L

def pinId (n : ℕ) : Pin al v n → ℕ
  | .inl z => ax (letterId bl z)
  | .inr (j,z) => ix j (recordId al z)

theorem pin_inj (n : ℕ) : Function.Injective (pinId al bl v n) := by
  rintro (r|⟨(_|_),r⟩) (s|⟨(_|_),s⟩) <;>
    simp [pinId,ax,ix,code_inj.eq_iff,(letter_inj bl).eq_iff,(record_inj al (v n)).eq_iff]

def pins (x : RawTriple) :=
  (alphabet bl).map ax ++ (cross [false,true] (records al x)).map (fun z => ix z.1 z.2)

theorem pins_rec : Primrec (pins al bl) := by
  change Primrec (fun x => pins al bl x)
  unfold pins ix
  exact appendP (.const _) (mapP (crossP (.const _) (records_rec al)) (by routine))

theorem pins_eq (n : ℕ) : pins al bl (stream al v n) =
    (sockets al bl v n).states.map (pinId al bl v n) := by
  rw [pins,stream,records_eq,← List.map_id (l := [false,true]),← map_cross id (recordId al)]
  simp only [sockets,proofList,bitList,listSum,listPair,listBool,List.map_append,List.map_map,alphabet]
  rfl

def ordinal (x : RawTriple × ℕ) := (pins al bl x.1).idxOf x.2
def address (n : ℕ) (i : Pin al v n) :=
  false :: List.replicate (ordinal al bl (stream al v n,pinId al bl v n i)) true

theorem address_exact (n : ℕ) (i : Pin al v n) (t : Board K) :
    subtree t (address al bl v n i) = probe i (sockets al bl v n).states t := by
  dsimp only [address,ordinal]
  rw [pins_eq]
  exact path_probe (pin_inj _ _ _ _) _ _ ((sockets al bl v n).all _) _

abbrev lit (n : ℕ) := panel (K := K) (address al bl v n)
abbrev Connected (f : Device (RawTriple × ℕ)) :=
  ∀ n, Ports (stream al v n) (pins al bl) (pinId al bl v n) (sockets al bl v n)
    f (labelView K) K (socket (address al bl v n) K)

theorem connected : ∃ f, Connected al bl v f := by
  obtain ⟨d,w⟩ := constant RawTriple (letter_inj (listPair (boards K) listBool))
    (root_letter K (fun z : Letter K × Bool => z.2 = true))
  have k : Primrec (ordinal al bl) := idxP ((pins_rec al bl).comp .fst) .snd
  refine ⟨pathD (pullD d Prod.fst .fst) _ k,fun n =>
    ⟨pin_inj _ _ _ _,pins_eq _ _ _ _,fun i => ?_⟩⟩
  apply path_exact (L := fun t : View K => (t []).2 = true)
  obtain ⟨S,B,q,s,m,e⟩ := w (stream al v n)
  exact ⟨S,B,q,s,⟨m.injective,m.mem,m.init,m.delta⟩,e⟩

end Cost
end Index
