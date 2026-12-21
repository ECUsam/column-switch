import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The Vandermonde mother code over an arbitrary field. Messages are
coefficient vectors, including trailing zeros. Distinct evaluation points
suffice, with no primality or power-of-two restriction on the length. -/
open Finset Polynomial
noncomputable section
namespace CST2.MotherRoot

variable {F : Type*} [Field F] {k n : ℕ}

/-- Product of a Vandermonde row with a message column. -/
def row (a : F) (m : Fin k → F) : F := ∑ j, a ^ j.val * m j

def poly (m : Fin k → F) : F[X] := ∑ j, C (m j) * X ^ j.val

theorem coeff_poly (m : Fin k → F) (i : Fin k) : (poly m).coeff i.val = m i := by
  rw [poly,finsetSum_coeff,sum_eq_single_of_mem i (mem_univ i)]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hji
    exact (coeff_C_mul_X_pow _ _ _).trans (ite_eq_right fun h => hji (Fin.ext h.symm))

theorem poly_ne (m : Fin k → F) (hm : m ≠ 0) : poly m ≠ 0 := by
  intro hz
  apply hm
  funext i
  rw [← coeff_poly m i,hz,coeff_zero]
  rfl

theorem degree_bound (m : Fin k → F) : (poly m).natDegree ≤ k - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt i.isLt)

theorem eval_poly (a : F) (m : Fin k → F) : (poly m).eval a = row a m := by
  rw [poly,eval_finsetSum,row]
  exact sum_congr rfl fun j _ => by rw [eval_mul,eval_C,eval_pow,eval_X,mul_comm]

variable [DecidableEq F]

/-- Count row indices, not just distinct field elements. -/
theorem zeros (a : Fin n → F) (ha : Function.Injective a)
    (m : Fin k → F) (hm : m ≠ 0) :
    (univ.filter fun i => row (a i) m = 0).card ≤ k - 1 := by
  let z := univ.filter fun i => row (a i) m = 0
  have sub : z.image a ⊆ (poly m).roots.toFinset := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    rw [Multiset.mem_toFinset,mem_roots (poly_ne m hm),IsRoot.def,eval_poly]
    exact (mem_filter.mp hi).2
  calc
    z.card = (z.image a).card := (card_image_of_injective z ha).symm
    _ ≤ (poly m).roots.toFinset.card := card_le_card sub
    _ ≤ (poly m).roots.card := Multiset.toFinset_card_le _
    _ ≤ (poly m).natDegree := card_roots' _
    _ ≤ k - 1 := degree_bound m

omit [DecidableEq F] in
theorem powers (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective (fun i : Fin n => ζ ^ i.val) :=
  fun i j eq => Fin.ext (hζ.pow_inj i.isLt j.isLt eq)

theorem primitive (ζ : F) (hζ : IsPrimitiveRoot ζ n)
    (m : Fin k → F) (hm : m ≠ 0) :
    (univ.filter fun i : Fin n => row (ζ ^ i.val) m = 0).card ≤ k - 1 :=
  zeros _ (powers ζ hζ) m hm

theorem order (ζ : F) (hζ : orderOf ζ = n)
    (m : Fin k → F) (hm : m ≠ 0) :
    (univ.filter fun i : Fin n => row (ζ ^ i.val) m = 0).card ≤ k - 1 :=
  primitive ζ (IsPrimitiveRoot.iff_orderOf.mpr hζ) m hm

omit [DecidableEq F] in
theorem row_sub (a : F) (m v : Fin k → F) :
    row a (m - v) = row a m - row a v := by
  simp only [row,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem agreement (a : Fin n → F) (ha : Function.Injective a)
    (m v : Fin k → F) (hne : m ≠ v) :
    (univ.filter fun i => row (a i) m = row (a i) v).card ≤ k - 1 := by
  simpa only [row_sub,sub_eq_zero] using zeros a ha (m - v) (sub_ne_zero.mpr hne)

/-- Distance in integral form. This also covers puncturing to fewer
than k evaluation points, when the lower bound becomes vacuous. -/
theorem distance (a : Fin n → F) (ha : Function.Injective a)
    (m v : Fin k → F) (hne : m ≠ v) :
    n - (k - 1) ≤ (univ.filter fun i => row (a i) m ≠ row (a i) v).card := by
  have e := card_filter_add_card_filter_not (s := univ)
    (fun i => row (a i) m = row (a i) v)
  rw [card_univ,Fintype.card_fin] at e
  apply Nat.sub_le_iff_le_add.mpr
  rw [add_comm] at e
  exact e.ge.trans (Nat.add_le_add_left (agreement a ha m v hne) _)

end CST2.MotherRoot

#print axioms CST2.MotherRoot.coeff_poly
#print axioms CST2.MotherRoot.poly_ne
#print axioms CST2.MotherRoot.degree_bound
#print axioms CST2.MotherRoot.eval_poly
#print axioms CST2.MotherRoot.zeros
#print axioms CST2.MotherRoot.powers
#print axioms CST2.MotherRoot.primitive
#print axioms CST2.MotherRoot.order
#print axioms CST2.MotherRoot.row_sub
#print axioms CST2.MotherRoot.agreement
#print axioms CST2.MotherRoot.distance
