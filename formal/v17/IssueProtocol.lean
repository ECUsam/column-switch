import TensorProfile
import PhaseDeskRates
import Mathlib.Tactic.FinCases

/-! The common three-table geometry and the two different draw plans.
The first two tariff entries charge the current table's sample, not
the destination table's. The final sample has no crossing term. -/
open scoped Classical
noncomputable section
namespace CST2.IssueProtocol
open WorkNumbers TensorProfile PhaseKeys
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable (u : Family) (p : ℕ)

def middle : Stage :=
  match u with
  | .swift => ⟨32768,2048,8932,2530,62,3948581153541897⟩
  | .dense => ⟨32768,2048,7800,2530,57,3948581153541897⟩

def tables (r : Profile) := r.head :: (r.middle ++ [r.last])

def samples : List ℕ :=
  match u with
  | .swift => [134,62,51]
  | .dense => [115,57,47]

def thresholds : List ℕ :=
  match u with
  | .swift => [35714,8932,1580]
  | .dense => [32318,7800,1362]

def gates : List ℕ := [7611029118408539,3948581153541897,60930215699414710]

theorem sequence : tables (profile u p) =
    [(profile u p).head,middle u,(profile u p).last] := by cases u <;> rfl

theorem switches : StageFees.adjacent (profile u p) =
    [((profile u p).head,middle u),(middle u,(profile u p).last)] := by cases u <;> rfl

theorem geometry :
    let xs := tables (profile u p)
    xs.length = 3 ∧ (StageFees.adjacent (profile u p)).length = 2 ∧
    xs.map Stage.n = [2^16,2^15,2^13] ∧ xs.map Stage.k = [2^14,2^11,2^8] ∧
    xs.map Stage.L = [2530,2530,2530] ∧ xs.map Stage.s = samples u ∧
    xs.map Stage.T = thresholds u ∧ xs.map Stage.g = gates ∧
    (profile u p).packed = true ∧ q (profile u p) = p^2 := by
  cases u <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem draws : ((tables (profile u p)).map Stage.s).sum =
    match u with | .swift => 247 | .dense => 219 := by cases u <;> rfl

theorem tails :
    let r := profile u p
    let pairs := StageFees.adjacent r
    pairs.map (fun e => StageFees.seeds r e.2) = [34,34] ∧
    pairs.map (fun e => StageFees.rank r e.2) = [2432,304] ∧
    (∀ e ∈ pairs, e.1.k = 8*e.2.k ∧ 28 ≤ e.1.s) ∧ r.last.k = 2^8 := by
  refine ⟨?_,?_,?_,?_⟩
  · cases u <;> rfl
  · cases u <;> rfl
  · intro e he
    rw [switches] at he
    rcases List.mem_cons.mp he with rfl | h
    · cases u <;> first | exact ⟨rfl,show 28 ≤ 134 by decide⟩ | exact ⟨rfl,show 28 ≤ 115 by decide⟩
    · have eq := List.mem_singleton.mp h
      subst e
      cases u <;> first | exact ⟨rfl,show 28 ≤ 62 by decide⟩ | exact ⟨rfl,show 28 ≤ 57 by decide⟩
  · cases u <;> rfl

def stage : Fin 3 → StageId (profile u p)
  | 0 => .adjacent (profile u p).head (middle u) (by rw [switches]; exact .head _)
  | 1 => .adjacent (middle u) (profile u p).last (by rw [switches]; exact .tail _ (.head _))
  | 2 => .terminal

def rate (i : Fin 3) := tariff (stage u p i)

theorem tariffs : ([0,1,2] : List (Fin 3)).map (rate u p) = etas (profile u p) := by
  cases u <;> rfl

theorem cutoffs :
    ([0,1,2] : List (Fin 3)).map (fun i => (rate u p i).2) = gates := by cases u <;> rfl

theorem positive (i : Fin 3) : 0 < (rate u p i).2 ∧ (rate u p i).2 < 2^64 := by
  have mem : (rate u p i).2 ∈ gates := by
    rw [← cutoffs u p]
    exact List.mem_map.mpr ⟨i,by fin_cases i <;> decide,rfl⟩
  have ok (g : ℕ) (hg : g ∈ gates) : 0 < g ∧ g < 2^64 := by
    simp [gates] at hg
    rcases hg with rfl|rfl|rfl <;> decide +kernel
  exact ok _ mem

variable {J A : Type} {Y : J → Type} (D : GatePath.Codec A Y)
    (pick : A → Fin 3) (law : ∀ x, D.rate x = rate u p (pick x))

def rates : PhaseDeskRates.Rates D (profile u p) where
  stage x := stage u p (pick x)
  price := law

include law in
theorem desk_price (x : A) : D.rate x = tariff ((rates u p D pick law).stage x) :=
  law x

end CST2.IssueProtocol
#print axioms CST2.IssueProtocol.sequence
#print axioms CST2.IssueProtocol.switches
#print axioms CST2.IssueProtocol.geometry
#print axioms CST2.IssueProtocol.draws
#print axioms CST2.IssueProtocol.tails
#print axioms CST2.IssueProtocol.tariffs
#print axioms CST2.IssueProtocol.cutoffs
#print axioms CST2.IssueProtocol.positive
#print axioms CST2.IssueProtocol.desk_price
