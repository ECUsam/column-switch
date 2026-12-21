import SwiftSetup

/-! Swift on the three actual message lengths. The characteristic
test controls the Cauchy nodes and the cardinality test controls
the full aggregate comparison with uniform seed blocks. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.SwiftPack
open TensorSetup ExposureSystematic SwiftRows ExposureSwiftMatrix TensorCover
set_option maxHeartbeats 4700000
set_option maxRecDepth 10500

variable {F Ω R : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype Ω]
  [Fintype R] [Nonempty R] {n m k len : ℕ} (e : Ω ≃ Seeds F m n × R)
  (hk : k = 8*2^n) (hl : len = m*2^n)

def matrix := SwiftRows.matrix (seed F m) (fun v => (e v).1) hk hl

theorem size {q : ℕ} (h : GeoSetup.Bear q)
    (hc : m ≤ 256) (hm : n ≤ 11) (M : ℕ) (hM : M ≤ 2^n) :
    2*((m+8)*M) < q := by
  have u := hM.trans (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm)
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (Nat.add_le_add_right hc 8) u)) ?_
  rcases h with rfl|rfl <;> decide

def certified (p : ℕ) [CharP F p] (big : 264 < p)
    (odd : (2:F) ≠ 0) (q : GeoSetup.Bear (Fintype.card F)) (Z : ℕ)
    (hb : 8 ≤ m) (hc : m ≤ 256) (hm : n ≤ 11) (hz : (8-1)*2^n ≤ Z) :
    GeoSetup.scalar (matrix e hk hl) 8 Z := by
  have tab : parameters (Fintype.card F) 8 k len 1 Z =
      ExposureTable.scalar (Fintype.card F) 8 m n Z 2 2 := by
    rw [hk,hl,ExposureTable.swift]
  have rank := ExposureSystematic.full F p m (by omega) hb
  unfold GeoSetup.scalar
  rw [tab]
  exact ⟨fun M => ExposureBad.excess Z M (fun v => rows (seed F m) (e v).1),
    SwiftRows.cover (seed F m) (fun v => (e v).1) odd hb rank hk hl Z hz,fun M hM =>
      SwiftSetup.exposure (seed F m) e odd Z hb rank (by decide)
        (size q hc hm M (mem_Icc.mp hM).2)⟩

structure Inputs (Ω F : Type) [Field F] where
  first : Type
  second : Type
  third : Type
  hf : Fintype first
  hs : Fintype second
  ht : Fintype third
  nf : Nonempty first
  ns : Nonempty second
  nt : Nonempty third
  head : Ω ≃ Seeds F 32 11 × first
  mid : Ω ≃ Seeds F 128 8 × second
  last : Ω ≃ Seeds F 256 5 × third

variable (z : Inputs Ω F)
def tables : Matrices Ω F where
  head := matrix z.head (by decide) (by decide)
  mid := matrix z.mid (by decide) (by decide)
  last := matrix z.last (by decide) (by decide)

def diagonal (p : ℕ) [CharP F p] (big : 264 < p)
    (odd : (2:F) ≠ 0) (q : GeoSetup.Bear (Fintype.card F)) : GeoSetup.Diagonal (tables z) := by
  letI := z.hf
  letI := z.hs
  letI := z.ht
  letI := z.nf
  letI := z.ns
  letI := z.nt
  exact ⟨certified z.head (by decide) (by decide) p big odd q 19456
      (by decide) (by decide) (by decide) (by decide),
    certified z.mid (by decide) (by decide) p big odd q 2432
      (by decide) (by decide) (by decide) (by decide),
    certified z.last (by decide) (by decide) p big odd q 304
      (by decide) (by decide) (by decide) (by decide)⟩

def evidence (p : ℕ) [CharP F p] (big : 264 < p)
    (odd : (2:F) ≠ 0) (q : GeoSetup.Bear (Fintype.card F)) : Swift (tables z) :=
  GeoSetup.swift _ q (diagonal z p big odd q)

end CST2.SwiftPack
#print axioms CST2.SwiftPack.size
