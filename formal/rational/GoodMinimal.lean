import Mathlib.Tactic.LinearCombination
import GoodSlope

/-!
The minimal-degree denominator divides every exact representation whose
cross product lies within the interpolation window. No cancellation is
performed by evaluation. This includes points where the denominator vanishes.
-/
noncomputable section
open Polynomial
namespace RationalSwitch.Good
open scoped Classical
variable {F : Type} [Field F] {n b l : ℕ} {x V W : Fin n → F}
    {S : Finset (Fin n)} {D E P Q : F[X]}

def Fits (x : Fin n → F) (S : Finset (Fin n)) (V : Fin n → F) (D P : F[X]) : Prop :=
  ∀ i ∈ S, D.eval (x i) * V i = P.eval (x i)

def Represents (b : ℕ) (x : Fin n → F) (S : Finset (Fin n))
    (V : Fin n → F) (D : F[X]) : Prop :=
  ∃ P, P.natDegree < b ∧ Fits x S V D P

def Admits (b l : ℕ) (x : Fin n → F) (S : Finset (Fin n))
    (V : Fin n → F) (D : F[X]) : Prop :=
  D ≠ 0 ∧ D.natDegree ≤ l ∧ Represents b x S V D

def IsMinimal (b l : ℕ) (x : Fin n → F) (S : Finset (Fin n))
    (V : Fin n → F) (D : F[X]) : Prop :=
  Admits b l x S V D ∧ ∀ E, Admits b l x S V E → D.natDegree ≤ E.natDegree

theorem choose_minimum (h : ∃ D, Admits b l x S V D) :
    ∃ D, IsMinimal b l x S V D := by
  have e : ∃ d : ℕ, ∃ D, Admits b l x S V D ∧ D.natDegree = d := by
    obtain ⟨D, hd⟩ := h
    exact ⟨_, D, hd, rfl⟩
  obtain ⟨D, hd, hdeg⟩ := Nat.find_spec e
  exact ⟨D, hd, fun E he => hdeg.trans_le (Nat.find_min' e ⟨E, he, rfl⟩)⟩

/-- Also yields uniqueness of the rational fraction on each large support. -/
theorem cross_identity (hx : Function.Injective x) (hp : Fits x S V D P)
    (hq : Fits x S V E Q) (hsize : max (D.natDegree + Q.natDegree)
      (E.natDegree + P.natDegree) < S.card) : D * Q = E * P := by
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun i : ↥S => x i.val)
    (fun _ _ h => Subtype.ext (hx h))
  · intro i
    rw [eval_mul, eval_mul, ← hp i.val i.property, ← hq i.val i.property]
    ring
  rw [Fintype.card_coe]
  exact (max_le_max natDegree_mul_le natDegree_mul_le).trans_lt hsize

theorem minimal_dvd (hx : Function.Injective x) (hs : b + 2*l ≤ S.card)
    (hd : IsMinimal b l x S V D) (he : E.natDegree ≤ 2*l)
    (hQ : Represents (b + l) x S V E) : D ∣ E := by
  obtain ⟨⟨hd0, hdeg, P, hp, hfit⟩, hmin⟩ := hd
  obtain ⟨Q, hq, heq⟩ := hQ
  have hcross := cross_identity hx hfit heq (by omega)
  by_cases hz : D.natDegree = 0
  · obtain ⟨a, ha, e⟩ := constant_of_degree_zero hd0 hz
    rw [e]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha)).dvd
  have hr := natDegree_mod_lt E hz
  have hrem : E % D = E - E / D * D :=
    eq_sub_of_add_eq (EuclideanDomain.mod_add_div' E D)
  let N := Q - E / D * P
  have hn : N * D = E % D * P := by
    unfold N
    rw [hrem]
    linear_combination hcross
  have hn' : N.natDegree < b := by
    by_cases hn0 : N = 0
    · rw [hn0, natDegree_zero]
      omega
    have heq' : (N * D).natDegree ≤ (E % D).natDegree + P.natDegree := by
      rw [hn]
      exact natDegree_mul_le
    rw [natDegree_mul hn0 hd0] at heq'
    omega
  apply EuclideanDomain.mod_eq_zero.mp
  by_contra hne
  apply (not_le_of_gt hr) (hmin (E % D) ⟨hne, by omega, N, hn', ?_⟩)
  intro i hi
  unfold N
  rw [hrem, eval_sub, eval_mul, eval_sub, eval_mul, ← hfit i hi, ← heq i hi]
  ring

theorem represents_combine (hv : Represents b x S V D) (hw : Represents b x S W D)
    {Y : Fin n → F} {a c : F} (h : ∀ i, Y i = a * V i + c * W i) :
    Represents b x S Y D := by
  obtain ⟨P, hp, hf⟩ := hv
  obtain ⟨Q, hq, hg⟩ := hw
  refine ⟨C a * P + C c * Q, ?_, ?_⟩
  · exact (natDegree_add_le _ _).trans_lt (max_lt
      ((natDegree_C_mul_le _ _).trans_lt hp) ((natDegree_C_mul_le _ _).trans_lt hq))
  intro i hi
  rw [h, eval_add, eval_mul, eval_mul, eval_C, eval_C, ← hf i hi, ← hg i hi]
  ring

theorem represents_lift (hv : Admits b l x S V D) (he : D ∣ E)
    (hm : ∃ K : F[X], K ≠ 0 ∧ K.natDegree ≤ l ∧ E ∣ D * K) :
    Represents (b+l) x S V E := by
  obtain ⟨hd, _, P, hp, hf⟩ := hv
  obtain ⟨K, hk, hkl, hdiv⟩ := hm
  obtain ⟨L, rfl⟩ := he
  have hl : L.natDegree ≤ l :=
    (natDegree_le_of_dvd ((mul_dvd_mul_iff_left hd).mp hdiv) hk).trans hkl
  refine ⟨P * L, natDegree_mul_le.trans_lt (by omega), ?_⟩
  intro i hi
  rw [eval_mul, eval_mul, ← hf i hi]
  ring

/-- Two points of an affine line determine its origin. Their lcm is a valid
denominator for that origin, even when one of the multipliers is zero. -/
theorem pair_dvd (hx : Function.Injective x) (hs : b + 2*l ≤ S.card)
    (hd : IsMinimal b l x S V D) {t u : F} (htu : t ≠ u)
    (ht : Admits b l x S (V + t • W) P) (hu : Admits b l x S (V + u • W) Q) :
    D ∣ lcm P Q := by
  have hp := represents_lift ht (dvd_lcm_left P Q)
    ⟨Q, hu.1, hu.2.1, lcm_dvd_mul _ _⟩
  have hq := represents_lift hu (dvd_lcm_right P Q)
    ⟨P, ht.1, ht.2.1, by rw [mul_comm Q]; exact lcm_dvd_mul _ _⟩
  apply minimal_dvd hx hs hd
  · apply (natDegree_le_of_dvd (lcm_dvd_mul P Q) (mul_ne_zero ht.1 hu.1)).trans
    apply natDegree_mul_le.trans
    have := ht.2.1
    have := hu.2.1
    omega
  apply represents_combine hp hq (a := -u * (t-u)⁻¹) (c := t * (t-u)⁻¹)
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have e := mul_inv_cancel₀ (sub_ne_zero.mpr htu)
  linear_combination -(V i) * e

end RationalSwitch.Good
