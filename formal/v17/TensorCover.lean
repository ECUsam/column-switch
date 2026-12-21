import TensorOrders
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum

/-! E.2. Sum the support bounds using the per-support integer tests.
N = d*r. The term is written with q^(b*M) cancelled, valid when
b*M ≤ u M. Each dimension uses at most N slots. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TensorCover
set_option maxHeartbeats 2500000

structure Table where
  N : ℕ
  lo : ℕ
  q : ℕ
  b : ℕ
  m : ℕ
  a : ℕ
  γ : ℕ
  ρ : ℕ
  ω : ℕ → ℕ
  u : ℕ → ℕ

variable (p : Table)

def slots := Icc p.lo p.N

def numerator (M : ℕ) : ℕ :=
  p.ρ * p.ω M * p.N.choose M * p.a^M * (p.m*M).choose (p.u M) * p.γ^(p.u M)

def denom (M : ℕ) : ℕ := (p.q-1)*p.q^(p.u M-p.b*M)

def term (M : ℕ) : ℚ := (numerator p M : ℚ) / (denom p M : ℚ)

structure Checked : Prop where
  start : 1 ≤ p.lo
  stop : p.lo ≤ p.N
  exp : ∀ M ∈ slots p, p.b*M ≤ p.u M
  check : ∀ M ∈ slots p, 2^165*p.N*numerator p M < denom p M

theorem diagonal (M : ℕ)
    (h : 2^165*p.N*numerator p M < (p.q-1)^(p.u M-p.b*M+1)) :
    2^165*p.N*numerator p M < denom p M := by
  rw [pow_succ' (p.q-1)] at h
  exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

theorem restore (c : Checked p) (M : ℕ) (hm : M ∈ slots p) :
    term p M =
      ((numerator p M : ℚ) * (p.q : ℚ)^(p.b*M)) /
        (((p.q-1 : ℕ) : ℚ)*(p.q : ℚ)^(p.u M)) := by
  have hd : 0 < denom p M := Nat.zero_lt_of_lt (c.check M hm)
  have hq : 0 < p.q := by
    by_contra! h
    have e : p.q = 0 := by omega
    simp [denom,e] at hd
  have he : (p.q : ℚ)^(p.u M) =
      (p.q : ℚ)^(p.u M-p.b*M) * (p.q : ℚ)^(p.b*M) := by
    rw [← pow_add,Nat.sub_add_cancel (c.exp M hm)]
  rw [term,denom,Nat.cast_mul,Nat.cast_pow,he,← mul_assoc,
    mul_div_mul_right _ _ (pow_ne_zero _ (Nat.cast_pos.mpr hq).ne')]

theorem single (c : Checked p) (M : ℕ) (hm : M ∈ slots p) :
    ((2 : ℚ)^165*p.N) * term p M < 1 := by
  have d : (0 : ℚ) < denom p M := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (c.check M hm))
  rw [term,← mul_div_assoc,div_lt_iff₀ d,one_mul]
  have h := (Nat.cast_lt (α := ℚ)).mpr (c.check M hm)
  simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using h

theorem total (c : Checked p) : ∑ M ∈ slots p, term p M < 1/(2:ℚ)^165 := by
  have hn : (0:ℚ) < p.N := Nat.cast_pos.mpr (c.start.trans c.stop)
  have cnt : (slots p).card ≤ p.N := by
    rw [slots,Nat.card_Icc]
    have := c.start
    omega
  have pos : (slots p).Nonempty := ⟨p.lo,mem_Icc.mpr ⟨le_rfl,c.stop⟩⟩
  have hs : ((2:ℚ)^165*p.N) * (∑ M ∈ slots p, term p M) < (p.N : ℚ) := by
    rw [mul_sum]
    apply lt_of_lt_of_le (sum_lt_sum_of_nonempty pos (single p c))
    simpa only [sum_const,nsmul_eq_mul,mul_one] using (Nat.cast_le (α:=ℚ)).mpr cnt
  rw [lt_div_iff₀ (pow_pos (by norm_num) _)]
  apply (mul_lt_mul_iff_left₀ hn).mp
  convert hs using 1 <;> ring

variable {Ω : Type} [Fintype Ω] {μ : Ω → ℚ}

def mass (μ : Ω → ℚ) (e : Ω → Prop) := ∑ x ∈ univ.filter e, μ x

theorem support (c : Checked p) (hμ : ∀ x, 0 ≤ μ x)
    (bad : Ω → Prop) (test : ℕ → Ω → Prop)
    (found : ∀ x, bad x → ∃ M ∈ slots p, test M x)
    (each : ∀ M ∈ slots p, mass μ (test M) ≤ term p M) :
    mass μ bad < 1/(2:ℚ)^165 := by
  have h := TensorOrders.cover hμ bad (fun i : slots p => test i.val) (by
    intro x hx
    obtain ⟨M,hm,e⟩ := found x hx
    exact ⟨⟨M,hm⟩,e⟩)
  apply lt_of_le_of_lt h
  have ht := total p c
  rw [← sum_attach, attach_eq_univ] at ht
  exact lt_of_le_of_lt (sum_le_sum fun i _ => each i.val i.property) ht

theorem dense (hμ : ∀ x, 0 ≤ μ x) (bad one two : Ω → Prop)
    (h : ∀ x, bad x → one x ∨ two x)
    (h1 : mass μ one < 1/(2:ℚ)^165) (h2 : mass μ two < 1/(2:ℚ)^165) :
    mass μ bad < 1/(2:ℚ)^164 := by
  have hu := TensorOrders.cover hμ bad (fun b : Bool => if b then one else two) (by
    intro x hx
    rcases h x hx with a | a
    · exact ⟨true,a⟩
    · exact ⟨false,a⟩)
  rw [Fintype.sum_bool] at hu
  apply lt_of_le_of_lt hu
  exact lt_of_lt_of_le (add_lt_add h1 h2) (by norm_num)

end CST2.TensorCover
#print axioms CST2.TensorCover.diagonal
#print axioms CST2.TensorCover.restore
#print axioms CST2.TensorCover.single
#print axioms CST2.TensorCover.total
#print axioms CST2.TensorCover.support
#print axioms CST2.TensorCover.dense
