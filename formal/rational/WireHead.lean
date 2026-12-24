import HeadValue
import HeadRead
import ComposeTruth

/-! Concrete semantics of the first two draws. The matrix reader is the
fixed right inverse on the projected support. Missing columns are absent
from its domain. The public point consists of 5 + 1 + 14 coordinates. -/
noncomputable section
open Finset CST2 CST2.Tensor CST2.Lift CST2.Coordinates CST2.RecordGeometry CST2.Bind
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxRecDepth 6800
set_option maxHeartbeats 2600000

abbrev Matrix (F : Type) [Field F] := MatrixMap F 5 14
abbrev Message (K : Type) := Word Bool 6 → Word Bool 14 → K
abbrev Candidate (F K : Type) [Field F] [Field K] [Algebra F K] :=
  (Word Bool 14 → F) →ₗ[F] K
abbrev Pair (K : Type) := MotherAnchor.Pair K 5 14
abbrev Sample (K : Type) := (Word Bool 5 → K) × (Fin 4 → K)

variable {F K : Type} [Field F] [Field K] [Algebra F K]
variable {k l c : Bool}

/-- The parameters are chosen once, before the tape. The scalar list
hypothesis is for the *whole* code, irrespective of the registered domain. -/
structure HeadCode (F K : Type) [Field F] [Field K] [Algebra F K]
    [Fintype F] [Fintype K] (k l : Bool) where
  D : Fin (headLen l) → Word Bool 14 → F
  list : ListBound F D (Head.T l) (Head.L l)
  card : Fintype.card F = Head.q k
  tower : Fintype.card K = Fintype.card F ^ 3
  φ : K ≃+* K
  ξ : K

structure Page (F : Type) (l : Bool) where
  present : Finset (Fin (headLen l))
  column : Fin (headLen l) → Word Bool 5 → F

structure Form (K : Type) where
  z : Pair K
  s : K
  t : Word K 5
  u : Word K 14
  rows : Fin 4 → Word Bool 5 → K
  value : K

variable [Fintype F] [Fintype K] (d : HeadCode F K k l) (p : Page F l)
  (a : Form K) (w : Sample K) (x : Candidate F K)

def Page.addr (p : Page F l) : p.present ↪ Fin (headLen l) :=
  ⟨Subtype.val, Subtype.val_injective⟩
def Page.cols (p : Page F l) := p.column ∘ p.addr
def sub := d.D ∘ p.addr
theorem scalar : ListBound F (sub d p) (Head.T l) (Head.L l) :=
  list_restrict d.list p.addr

def good (z : Pair K) := MotherTable.Valid K (sub d p) p.cols (Head.T l) Head.m z

def owners (z : Pair K) (v : K × K) (X : Matrix F) :=
  Head.T l ≤ (supp (sub d p) p.cols X).card ∧ MotherAnchor.keys z (embed K X) = v

theorem single {z : Pair K} (hg : good d p z) (v : K × K) :
    Set.Subsingleton {X | owners d p z v X} := by
  intro X h X' h'
  have mem : ∀ B, owners d p z v B →
      embed K B ∈ (parentsAt F (sub d p) p.cols (Head.T l)).image (embed K) :=
    fun B u => mem_image.mpr ⟨B, mem_filter.mpr ⟨mem_maps B, u.1⟩, rfl⟩
  exact embed_injective K (hg.1 (mem X h) (mem X' h') (h.2.trans h'.2.symm))

def qs (i : Fin 4) : Claim F K 5 14 :=
  query F (if i = 0 then chi 14 a.u else if i = 1 then d.φ.symm ∘ chi 14 a.u
    else if i = 2 then chi 14 a.z.1.2 else chi 14 a.z.2.2) (a.rows i)

def empty (F K : Type) [Field F] [Field K] [Algebra F K] : Claim F K 5 14 :=
  emptyQuery (chart F K (Word Bool 5)) (Word Bool 14 → F)

def front (v : K × K) :=
  (∑ i, chi 5 a.z.1.1 i * a.rows 2 i) = v.1 ∧
  (∑ i, chi 5 a.z.2.1 i * a.rows 3 i) = v.2 ∧
  HeadValue.answer d.φ d.ξ a.s a.t (a.rows 0) (a.rows 1) = a.value

def raw (X : Matrix F) : Message K := HeadValue.raw d.φ d.ξ X

def explains (a : Form K) (M : Message K) :=
  parent 6 14 M (HeadValue.suffix a.s 5 a.t, a.u) = a.value

def support := supp (sub d p) (observer F K (Word Bool 5) w.1 ∘ p.cols) x

def exactSet := (support d p w x).image p.addr

def extract : Matrix F := rep F (sub d p) p.cols (support d p w x)

def contract (X : Matrix F) := Matches (empty F K) (qs d a) X

def defect :=
  (empty F K).pass (CST2.Head.obs w) x + ∑ i, w.2 i * (qs d a i).pass (CST2.Head.obs w) x

theorem read_correct {v : K × K} (ha : front d a v) (X : Matrix F)
    (h : contract d a X) :
    MotherAnchor.keys a.z (embed K X) = v ∧ explains a (raw d X) :=
  ⟨MotherProjection.read_key
    (show MotherProjection.Checked a.z v (qs d a) from
      ⟨2, 3, a.rows 2, a.rows 3, rfl, rfl, ha.1, ha.2.1⟩) h,
    HeadValue.packed_read (r := a.u) (t := a.t) (A₀ := a.rows 0) (A₁ := a.rows 1)
      d.φ d.ξ a.s 0 1 rfl rfl ha.2.2 X h⟩

/-- The paper extractor checks exact support, projected value and all
four contractions, not just the cardinality of a corresponding support. -/
def exactRead := HeadExtract.run (sub d p) p.cols (Head.T l) w.1 x =
    some (extract d p w x) ∧ contract d a (extract d p w x)

theorem lift (ht : Head.T l ≤ ((exactSet d p w x).image Fin.val).card)
    (hp : defect d a w x = 0)
    (h : w ∉ sampleFailures (sub d p) p.cols (Head.T l) (empty F K) (qs d a)) :
    (Head.T l ≤ (supp (sub d p) p.cols (extract d p w x)).card ∧
      exactRead d p a w x) ∧
      contract d a (extract d p w x) := by
  rw [card_image_of_injective _ Fin.val_injective, exactSet,
    card_image_of_injective _ p.addr.injective] at ht
  obtain ⟨X, hX⟩ := CST2.Head.lift_all h x ht hp
  have eq := hX.1
  rw [CST2.Head.obs, chart_res] at eq
  have hx : extract d p w x = X :=
    HeadExtract.interpolate (scalar d p) (d.card.symm ▸ (Head.params k l).2.1) ht eq.symm.subset
  unfold exactRead
  rw [hx, eq]
  exact ⟨⟨ht, HeadExtract.run_witness (scalar d p)
    (d.card.symm ▸ (Head.params k l).2.1) ht hX, hX.2.2⟩, hX.2.2⟩

end RationalSwitch.Wire
