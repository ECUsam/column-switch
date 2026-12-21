/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors of upstream definitions: Quang Dao

The five numerical definitions below are copied from ArkLib revision
0044e036, ArkLib/Data/CodingTheory/HiddenDerivative, files
Interpolation/FirstOrder/{CurveRank,CurveHeightCounting}.lean and
Parameters/FirstOrder/AgreementCounting.lean. The namespace, imports
and certificate proofs are specific to this supplement.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A finite interpolation certificate for the Hybrid scalar RS head.
The numbers here are for the shifted-height theorem, not the general
closed-form cutoff used to choose the published Hybrid list budget. -/
open Finset
namespace CST2.HybridArkNumbers
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def firstOrderGradedSourceCount (D A m M s t : ℕ) : ℕ :=
  if s + (D - 1) * t < m * A then min t s + 1 - (t - M) else 0

def firstOrderGradedRankBound (D A m M t : ℕ) : ℕ :=
  ∑ s ∈ Finset.range m, min (m - s) (firstOrderGradedSourceCount D A m M s t)

def firstOrderCurveShiftedRowSlotBound
    (D A m M μ n ℓ h : ℕ) : ℕ :=
  Finset.sum (Finset.range (μ + 1)) fun t ↦
    n * firstOrderGradedRankBound D A m M t * (h + 1 - ℓ * t)

def firstOrderCurveShiftedHeightSlotCount (D A m M μ ℓ h : ℕ) : ℕ :=
  Finset.sum (Finset.range (μ + 1)) fun t ↦
    Finset.sum (Finset.range (min t M + 1)) fun b ↦
      (m * A + b - D * t) * (h + 1 - ℓ * t)

def firstOrderListWeight (K : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | μ + 1, 0 => (μ + 1) + firstOrderListWeight K μ 0
  | μ + 1, M + 1 =>
      (μ + 1) * (1 + 2 * K * μ) + firstOrderListWeight K μ M

/-- The kernel can evaluate a direct primitive recursion without building
the finite sets or unfolding multiset quotients. -/
def sumTo (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  Nat.rec 0 (fun i s => s + f i) n

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range n, f i) = sumTo n f := by
  induction n with
  | zero => rw [range_zero, sum_empty]; rfl
  | succ n ih => rw [sum_range_succ, ih]; rfl

theorem rows :
    firstOrderCurveShiftedRowSlotBound 16383 30920 96 43 181 65536 1 7000 =
      64464654172160 := by
  simp only [firstOrderCurveShiftedRowSlotBound, firstOrderGradedRankBound, sumTo_eq]
  decide +kernel

theorem columns :
    firstOrderCurveShiftedHeightSlotCount 16383 30920 96 43 181 1 7000 =
      64473083502927 := by
  simp only [firstOrderCurveShiftedHeightSlotCount, sumTo_eq]
  decide +kernel

theorem surplus :
    firstOrderCurveShiftedRowSlotBound 16383 30920 96 43 181 65536 1 7000 <
      firstOrderCurveShiftedHeightSlotCount 16383 30920 96 43 181 1 7000 := by
  rw [rows, columns]
  decide +kernel

theorem weight : firstOrderListWeight 16384 181 43 = 36062576727 := by
  decide +kernel

theorem rounding :
    162578044189 * 14537 ≤ 65536 * 36062576727 ∧
    65536 * 36062576727 < 162578044190 * 14537 ∧
    162578044189 ≤ (8999889007802 : ℕ) := by
  decide +kernel

end CST2.HybridArkNumbers
#print axioms CST2.HybridArkNumbers.sumTo_eq
#print axioms CST2.HybridArkNumbers.rows
#print axioms CST2.HybridArkNumbers.columns
#print axioms CST2.HybridArkNumbers.surplus
#print axioms CST2.HybridArkNumbers.weight
#print axioms CST2.HybridArkNumbers.rounding
