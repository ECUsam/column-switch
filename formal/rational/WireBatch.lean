import WireHead

/-! The complete table and sampled scalar equation. The verifier rejects
queries at unavailable columns. Repeated positions retain their weights. -/
noncomputable section
open Finset CST2 CST2.Tensor CST2.Lift CST2.Coordinates CST2.Bind
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {k l : Bool} (d : HeadCode F K k l) (p : Page F l) (a : Form K) (w : Sample K)

abbrev Test (l : Bool) := Indices (headLen l) (headDraws l)
abbrev Weight (K : Type) (l : Bool) := Weights K (headDraws l)

def weights (i : Fin 4) :=
  if i = 0 then chi 14 a.u else if i = 1 then d.φ.symm ∘ chi 14 a.u
    else if i = 2 then chi 14 a.z.1.2 else chi 14 a.z.2.2

def vec (x : Word Bool 14 → K) : Candidate F K := observer F K (Word Bool 14) x

def diff (x : Candidate F K) (i : Fin (headLen l)) :=
  observer F K (Word Bool 5) w.1 (p.column i) - x (d.D i)

theorem at_zero (x : Candidate F K) {i : Fin (headLen l)} (h : i ∈ p.present) :
    i ∈ exactSet d p w x ↔ diff d p w x i = 0 := by
  rw [exactSet, mem_image, diff, sub_eq_zero]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact (mem_supp.mp hj).symm
  · intro he
    exact ⟨⟨i,h⟩, mem_supp.mpr he.symm, rfl⟩

variable (u : Test l) (η : Weight K l)

def W (j : Word Bool 14) :=
  (∑ i, w.2 i * weights d a i j) + ∑ i, η i * algebraMap F K (d.D (u i) j)

def V := (∑ i, w.2 i * CST2.Head.obs w (a.rows i)) +
    ∑ i, η i * observer F K (Word Bool 5) w.1 (p.column (u i))

omit [Fintype F] [Fintype K] in
theorem basis_vec (x : Word Bool 14 → K) (j : Word Bool 14) :
    vec (F := F) x (Pi.single j 1) = x j := by
  rw [vec, observer_apply]
  simp [Pi.single_apply]

theorem scalar_dot (x : Word Bool 14 → K) (i : Fin 4) :
    (qs d a i).scalar (vec x) = ∑ j, weights d a i j * x j := by
  change (query F (weights d a i) (a.rows i)).scalar (vec x) = _
  rw [query_scalar]
  exact sum_congr rfl fun j _ => by rw [basis_vec]

omit [Fintype F] [Fintype K] in
theorem row_dot (x : Word Bool 14 → K) (r : Word Bool 14 → F) :
    vec x r = ∑ j, algebraMap F K (r j) * x j := by
  rw [vec, observer_apply]
  simp only [Algebra.smul_def]

theorem equation (x : Word Bool 14 → K) :
    V p a w u η - ∑ j, W d a w u η j * x j =
      defect d a w (vec x) + ∑ i, η i * diff d p w (vec x) (u i) := by
  have hz : (empty F K).pass (CST2.Head.obs w) (vec x) = 0 := by
    simp [empty, emptyQuery, Query.pass]
  have hq (i : Fin 4) : (qs d a i).pass (CST2.Head.obs w) (vec x) =
      CST2.Head.obs w (a.rows i) - ∑ j, weights d a i j * x j := by
    rw [Query.pass, scalar_dot]
    rfl
  simp only [defect, hz, zero_add, hq, V, W, diff, row_dot, add_mul, sum_mul, sum_add_distrib,
    mul_sub, sum_sub_distrib, mul_sum, mul_assoc]
  rw [sum_comm (s := univ) (t := univ) (f := fun j i => w.2 i * (weights d a i j * x j)),
      sum_comm (s := univ) (t := univ)
        (f := fun j i => η i * (algebraMap F K (d.D (u i) j) * x j))]
  ring

end RationalSwitch.Wire
