import V16ParseItems
import DualSound

/-! A total map on typed openings. No alignment, acceptance or setup
test can remove an opening from the filed docket. The journal may be
bound before constructing the gate audit. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.V16Parse
open HonestRun ReverseFold ReverseThree ReverseBatch DualTurn
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
set_option genSizeOf false
set_option genInjectivity false

open DualRegister DualJournal DualPacket DualDocket

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] {p t : ℕ} [CharP F p] {c : Config Spec F K p}
    (j : Journal Spec) (x : Input c t)

def entry (u : Wire F K t) : Entry c j x.h t := ⟨u.ref, item j x u, u.slot⟩

def output : Result c t :=
  ⟨j, ⟨x.h, x.entries.map (entry j x), x.extras⟩⟩

theorem count : (output j x).batch.entries.length = x.entries.length :=
  List.length_map (entry j x)

theorem parsed : (output j x).parsed := by
  intro e he
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
  exact loaded j x u

theorem code_iff : (output j x).code ↔
    x.entries ≠ [] ∧ ¬ (RankFilter.Dist x.d₁ 2283 ∧ RankFilter.Dist x.d₂ 293) := by
  constructor
  · rintro ⟨e,he,hn⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    exact ⟨List.ne_nil_of_mem hu, fun ok => hn ((scalar_setup j x u).mpr ok)⟩
  · rintro ⟨ne,hn⟩
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil x.entries ne
    exact ⟨entry j x u, List.mem_map_of_mem hu, fun ok => hn ((scalar_setup j x u).mp ok)⟩

theorem code : (output j x).code →
    ¬ (RankFilter.Dist x.d₁ 2283 ∧ RankFilter.Dist x.d₂ 293) :=
  fun h => ((code_iff j x).mp h).2

open HybridExperiment DualCharges

variable {Ω X : Type} [Fintype Ω]

theorem aligned (j : Ω → Journal Spec) (x : Ω → Input c t)
    (a : Audit (fun w => output (j w) (x w))) (v : View Spec X a.gates)
    (he : ∀ w, j w = capture v w) : DualSound.Aligned v :=
  ⟨he, fun w => parsed (j w) (x w)⟩

end CST2.V16Parse

