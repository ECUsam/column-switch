import WitnessSet

/-! Appendix A.3. All deployed schedules satisfy the hypotheses of the
greedy selection and counting arguments. Scaling is applied to the
integer coefficient of v or v³ and separately to the final threshold. -/
namespace CST2.Witness

def scale (packed : Bool) (k v : ℕ) : ℕ :=
  if packed then if k = 64 then 5*v/512 else v/128 else v

def stepSize (i : ℕ) := if i = 1 then 2^52 else if i = 2 then 2^51 else 2^44
def exponent (i : ℕ) := if i = 3 then 3 else 1
def endpoint (i : ℕ) := if i = 3 then 3*2^61 else 2^60

def threshold (packed : Bool) (k i R v : ℕ) : ℕ :=
  if v = R + (if i = 1 then 4 else 3) then scale packed k (endpoint i)
  else scale packed k (stepSize i) * v ^ exponent i

/-- Since every coefficient is divisible by 512, the two fractional
scale factors give integers before multiplication by v or v³. -/
theorem shape (packed : Bool) (k i : ℕ) (hi : i ∈ ({1,2,3} : Finset ℕ)) :
    2 ≤ scale packed k (stepSize i) ∧ exponent i ≠ 0 ∧
    scale packed k (stepSize i) * 38 ^ exponent i < scale packed k (endpoint i) ∧
    512 ∣ stepSize i ∧ 512 ∣ endpoint i := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> cases packed <;> by_cases hk : k = 64 <;>
    simp only [scale, hk, ite_true, ite_false, Bool.false_eq_true] <;> decide +kernel

theorem schedule_aux (J b d e : ℕ) (hJ : 2 ≤ J) (hcap : J ≤ 38)
    (hb : 2 ≤ b) (hd : d ≠ 0) (he : b*38^d < e) :
    Schedule (fun v => if v = J then e else b * v^d) J := by
  refine ⟨hJ, ?_, ?_, ?_⟩
  · simp [show 0 ≠ J by omega, Nat.zero_pow (Nat.pos_of_ne_zero hd)]
  · simpa [show 1 ≠ J by omega] using hb
  · intro x _ y hy hxy
    change y ≤ J at hy
    have hx : x < J := hxy.trans_le hy
    simp only [ite_eq_right hx.ne]
    by_cases h : y = J
    · rw [ite_eq_left h]
      exact lt_of_le_of_lt (Nat.mul_le_mul_left b
        (Nat.pow_le_pow_left (hx.le.trans hcap) d)) he
    · rw [ite_eq_right h]
      exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hxy hd) (by omega)

theorem schedule (packed : Bool) (k i R : ℕ) (hi : i ∈ ({1,2,3} : Finset ℕ))
    (hR : R = 27 ∨ R = 34) :
    Schedule (threshold packed k i R) (R + (if i = 1 then 4 else 3)) := by
  obtain ⟨hb, hd, he, _, _⟩ := shape packed k i hi
  exact schedule_aux _ _ _ _ (by split <;> omega) (by split <;> omega) hb hd he

end CST2.Witness
#print axioms CST2.Witness.shape
#print axioms CST2.Witness.schedule_aux
#print axioms CST2.Witness.schedule
