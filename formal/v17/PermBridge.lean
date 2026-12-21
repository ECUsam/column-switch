import PermIdeal

/-! Fix one strategy and one finite simulated tape for all terminal
tests. Keep the choice of decidable equality for the permutation alphabet
the same when instantiating the result with byte vectors. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermBridge
open OnlineLoss PermProgram PermLog
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800

variable {W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
    {t : ℕ} (mix : R → R ≃ R)
    (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256) (ht : t ≤ 2^128)
    (c : Program (R × D) W)

def mass (t : ℕ) (c : Program (R × D) W) (bad : W → Prop) := probability t c bad

def strategy : Exec W t 0 :=
  (PermIdeal.exact_oracle mix hr hd ht c).choose

theorem exact_mass (bad : W → Prop) :
    mass t c bad = realProb (strategy mix hr hd ht c) bad :=
  (PermIdeal.exact_oracle mix hr hd ht c).choose_spec.2 bad

theorem tape [Nonempty W] :
    ∃ n : ℕ, 0 < n ∧ ∃ flag : Fin n → W, ∃ graph : Fin n → Log R D,
      PermCells.Nodes mix flag (fun u => (graph u).card) graph ∅ (strategy mix hr hd ht c) univ ∧
      Matches (strategy mix hr hd ht c) flag (fun u => (graph u).card) ∧
      (∀ u, PermSteps.Later mix ∅ (graph u)) ∧
      ∀ bad : W → Prop, mass t c bad ≤ ProductAverage.prob (fun u => bad (flag u)) +
        (∑ u, WorkBudget.sponge t (graph u).card) / (n:ℚ) := by
  have s := (PermIdeal.exact_oracle mix hr hd ht c).choose_spec
  obtain ⟨n,hn,f,g,h,m,l,u⟩ := PermGlobal.uniform s.1
  exact ⟨n,hn,f,g,h,m,l,fun bad => (s.2 bad).trans_le (u bad)⟩

end CST2.PermBridge
#print axioms CST2.PermBridge.exact_mass
#print axioms CST2.PermBridge.tape
