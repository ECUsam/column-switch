import ExposureDense
import ExposureMatrix
import ExposureBack

/-! Both exposure families for a physical dense matrix, and the
three concrete Dense16 matrices in a common public setup. -/
open Finset Module
open scoped Classical
noncomputable section
namespace CST2.DenseSetup
open Tensor ExposureSeed ExposureBad ExposureLabels ExposurePairs ExposureTable ExposureSizes
open TensorSetup TensorCover
set_option maxHeartbeats 5800000
set_option maxRecDepth 11500

variable {F Ω E : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Ω]
  [Fintype E] [Nonempty E] {n m k len : ℕ} (e : Ω ≃ Seed F 16 m n × E)
  (hk : k = 16*2^n) (hl : len = m*2^n)

def matrix (w : Ω) := ExposureMatrix.A (e w).1 hk hl

omit [Fintype Ω] [Fintype E] [Nonempty E] in
theorem zeroCover (Z : ℕ) (w : Ω) (bad : ¬DenseRows.zeroCap (matrix e hk hl w) Z) :
    ∃ M ∈ slots (scalar (Fintype.card F) 16 m n Z 1 1),
      excess Z M (fun v => (e v).1) w := by
  by_contra h
  apply bad
  apply ExposureMatrix.zero
  intro x hx
  by_contra! hz
  have up := scalar_upper x
  rw [TensorMask.number] at up
  exact h ⟨(ExposureLabels.support x).card,mem_Icc.mpr ⟨(scalar_pos x).mpr hx,up⟩,⟨x,rfl⟩,hx,hz⟩

omit [Fintype Ω] [Fintype E] [Nonempty E] in
theorem pairCover (Z D : ℕ) (w : Ω)
    (bad : DenseRows.zeroCap (matrix e hk hl w) Z ∧ ¬DenseRows.scoreCap (matrix e hk hl w) D) :
    ∃ M ∈ slots (pair (Fintype.card F) 16 m n D),
      violation Z D M (fun v => (e v).1) w := by
  by_contra h
  apply bad.2
  apply ExposureMatrix.score _ _ _ (ExposureMatrix.back _ _ _ bad.1)
  intro x hx bounds
  by_contra! hd
  have up := pair_upper x
  rw [TensorMask.number] at up
  have hn : x ≠ 0 := by
    intro he
    have g := rankZero x he
    exact (by decide : ¬2 ≤ (0:ℕ)) (le_trans hx g.le)
  exact h ⟨_,mem_Icc.mpr ⟨hx,up⟩,⟨x,rfl⟩,hn,bounds,hd⟩

def scalarLocal (odd : (2:F) ≠ 0) (Z : ℕ) : GeoSetup.scalar (matrix e hk hl) 16 Z := by
  have tab : parameters (Fintype.card F) 16 k len 1 Z =
      scalar (Fintype.card F) 16 m n Z 1 1 := by rw [hk,hl,dense]
  unfold GeoSetup.scalar
  rw [tab]
  exact ⟨fun M => excess Z M (fun v => (e v).1),zeroCover e hk hl Z,
    fun M _ => ExposureDense.scalar e odd Z M⟩

def pairLocal (odd : (2:F) ≠ 0) (Z D : ℕ) (hz : 2*Z ≤ D) :
    GeoSetup.triple (matrix e hk hl) Z D := by
  have tab : parameters (Fintype.card F) 16 k len 2 D =
      pair (Fintype.card F) 16 m n D := by rw [hk,hl,score]
  unfold GeoSetup.triple
  rw [tab]
  exact ⟨fun M => violation Z D M (fun v => (e v).1),pairCover e hk hl Z D,
    fun M _ => ExposureDense.pair e odd Z D M hz⟩

structure Seeds (Ω F : Type) where
  first : Type
  second : Type
  third : Type
  hf : Fintype first
  hs : Fintype second
  ht : Fintype third
  nf : Nonempty first
  ns : Nonempty second
  nt : Nonempty third
  head : Ω ≃ Seed F 16 64 10 × first
  mid : Ω ≃ Seed F 16 256 7 × second
  last : Ω ≃ Seed F 16 512 4 × third

variable (z : Seeds Ω F)
def tables : Matrices Ω F where
  head := matrix z.head (by decide) (by decide)
  mid := matrix z.mid (by decide) (by decide)
  last := matrix z.last (by decide) (by decide)

def full (odd : (2:F) ≠ 0) : GeoSetup.Full (tables z) := by
  letI := z.hf
  letI := z.hs
  letI := z.ht
  letI := z.nf
  letI := z.ns
  letI := z.nt
  exact ⟨scalarLocal z.head (by decide) (by decide) odd _,
    scalarLocal z.mid (by decide) (by decide) odd _,
    scalarLocal z.last (by decide) (by decide) odd _,
    pairLocal z.head (by decide) (by decide) odd _ _ (by decide),
    pairLocal z.mid (by decide) (by decide) odd _ _ (by decide),
    pairLocal z.last (by decide) (by decide) odd _ _ (by decide)⟩

def evidence (odd : (2:F) ≠ 0) (q : GeoSetup.Bear (Fintype.card F)) :
    Dense (tables z) := GeoSetup.dense _ q (full z odd)

end CST2.DenseSetup
#print axioms CST2.DenseSetup.zeroCover
#print axioms CST2.DenseSetup.pairCover
