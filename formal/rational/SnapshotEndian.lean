import SnapshotCanonical

/-! The SHA-format words returned by Merkle.pair retain exactly the
little-endian limbs consumed by the two column codecs. No permutation
of the words or of their four bytes is implicit in this correspondence. -/
noncomputable section
open Finset
namespace RationalSwitch.Snapshot
open Merkle
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500
set_option exponentiation.threshold 2048

theorem radix_lt {b : ℕ} (f : ℕ → ℕ) (n : ℕ) (hf : ∀ j, f j < b) :
    (∑ j ∈ range n, f j * b^j) < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, pow_succ]
    calc
      _ < b^n + f n * b^n := Nat.add_lt_add_right ih _
      _ = b^n * (f n + 1) := by ring
      _ ≤ b^n * b := Nat.mul_le_mul_left _ (hf n)

theorem radix_digit {b : ℕ} (f : ℕ → ℕ) (n : ℕ) (hf : ∀ j, f j < b)
    (j : ℕ) (hj : j < n) :
    (∑ i ∈ range n, f i * b^i) / b^j % b = f j := by
  induction n generalizing f j with
  | zero => omega
  | succ n ih =>
    have s : (∑ i ∈ range (n+1), f i * b^i) =
        f 0 + (∑ i ∈ range n, f (i+1) * b^i) * b := by
      rw [sum_range_succ', add_comm, sum_mul]
      simp only [pow_zero, mul_one, pow_succ, mul_assoc]
    rw [s]
    cases j with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf 0)]
    | succ j =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt (hf 0)),
        Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (fun i => f (i+1)) (fun i => hf (i+1)) j (by omega)

theorem octet_bound (b : Bytes) (i : ℕ) : octet b i < 256 := by
  unfold octet
  split
  · exact Fin.isLt _
  · decide

theorem sha32 (b : Bytes) (i : ℕ) : wordBE b i 4 < 2^32 := by
  change wordBE b i 4 < 256^4
  exact radix_lt (fun j => octet b (i+4-1-j)) 4 (fun j => octet_bound b _)

theorem half_limb (b : Bytes) (i j : ℕ) (hj : j < 8) :
    limb (part b i) j = wordLE b (i+4*j) 4 := by
  let f (n : ℕ) := wordBE b (i+4*n) 4
  have hf : ∀ n, f n < 2^32 := fun _ => sha32 b _
  have value : (part b i).val = ∑ n ∈ range 8, f n * (2^32)^n := by
    simp only [part, pow_mul]
    exact Nat.mod_eq_of_lt (radix_lt f 8 hf)
  have digit : (part b i).val / 2^(32*j) % 2^32 = f j := by
    rw [value, pow_mul]
    exact radix_digit f 8 hf j hj
  unfold limb
  rw [digit]
  unfold wordLE
  apply sum_congr rfl
  intro n hn
  have h := mem_range.mp hn
  have u := radix_digit (b := 256) (fun k => octet b (i+4*j+4-1-k)) 4
    (fun _ => octet_bound b _) (3-n) (by omega)
  have hx : i+4*j+4-1-(3-n) = i+4*j+n := by omega
  change f j / 256^(3-n) % 256 = octet b (i+4*j+4-1-(3-n)) at u
  rw [hx] at u
  exact congrArg (fun x => x * 256^n) u

theorem unpack_pair (xs : List Block) (j : ℕ) (b : Bytes)
    (h : xs.reverse[j / 16]? = some (pair b)) :
    unpack xs j = wordLE b (4 * (j % 16)) 4 := by
  unfold unpack
  rw [h]
  dsimp only [Option.getD, pair]
  by_cases low : j % 16 < 8
  · rw [ite_eq_left low, half_limb _ 0 _ (Nat.mod_lt _ (by decide : 0 < 8))]
    congr 1
    omega
  · rw [ite_eq_right low, half_limb _ 32 _ (Nat.mod_lt _ (by decide : 0 < 8))]
    congr 1
    omega

end RationalSwitch.Snapshot
