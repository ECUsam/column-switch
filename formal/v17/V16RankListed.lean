import V16RankOctet
import V16ParseZeros
import V16SwitchFirst
import V16ListCost

/-! Apply both list estimates to the exact two parser masks. The list
arguments are independent of the journal and cover every center, even
when several openings share the same code. -/
open scoped Classical
noncomputable section
namespace CST2.V16RankListed
open DualRegister DualJournal V16Parse V16RankTapes V16RankComplete V16TailWords
open V16Rank V16Tail V16Lists V16RankOctet
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000

attribute [local instance] V16RankOctet.channelEq

variable {F K : Type} [Field F] [Field K] [Fintype K] [Algebra F K]


def valid {n k : ℕ} (D : Code K n k) (m : Finset (Fin n)) (stage : WorkNumbers.Stage) :=
  ActualPoints.ListBound (fun i => (up (up D) i).prodMap (up (up D) i)) m stage.T stage.L

theorem lifted {n k l Z : ℕ} (order : Fin l ≃ Tensor.Word Bool k) (D : Fin n → Fin l → F)
    (m : Finset (Fin n)) (stage : WorkNumbers.Stage)
    (ok : CodeSimultaneous.bounds D (Branch → K) Z stage.T stage.L) :
    valid (lift K order D) m stage :=
  listed order D ok m

variable {Spec Ω : Type} [Fintype F] [Fintype Ω] {p t : ℕ} [CharP F p]

theorem parsed_lists {c : Config Spec F K p} (j : Journal Spec) (x : Input c t) (u : Wire F K t)
    (h₁ : valid x.d₁ (present (s₁ (c:=c) j u)) HybridLocal.middle)
    (h₂ : valid x.d₂ (present (s₂ (c:=c) j u)) HybridLocal.last) :
    V16Switch.Listed (item j x u).turns.first HybridLocal.middle ∧
    V16Switch.Listed (item j x u).turns.second HybridLocal.last :=
  ⟨h₁,h₂⟩

theorem both (c : Config Spec F K p) (e : Fin p × Fin p ≃ F) (b : Blocks Ω)
    (h : Ω → Streams K) (entries : Ω → List (Wire F K t)) (extras : Ω → Fin t → List Prop)
    (w : Ω) (j : Journal Spec) (u : Wire F K t) {a : First F} {v : Second F}
    (ha : complete c.prime (show 15 ≤ 32 by decide) e (b.first w) a)
    (hv : complete c.prime (show 13 ≤ 32 by decide) e (b.second w) v)
    (h₁ : V16ListCost.full K Branch one (points F p 2 32768) a)
    (h₂ : V16ListCost.full K Branch two (points F p 8 8192) v) :
    V16Switch.Listed (item j (V16RankRead.input c e b h entries extras w) u).turns.first
      HybridLocal.middle ∧
    V16Switch.Listed (item j (V16RankRead.input c e b h entries extras w) u).turns.second
      HybridLocal.last := by
  refine parsed_lists (c:=c) j (V16RankRead.input c e b h entries extras w) u ?_ ?_
  · rw [← V16ParseZeros.sample_eq ha] at h₁
    exact lifted (Z:=2283) (K:=K) (bits 11) (matrix 2048 (points F p 2 32768)
      (V16RankRead.sample c.prime (show 15 ≤ 32 by decide) e 19 (b.first w)))
      (present (s₁ (c:=c) j u)) HybridLocal.middle h₁
  · rw [← V16ParseZeros.sample_eq hv] at h₂
    exact lifted (Z:=293) (K:=K) (bits 8) (matrix 256 (points F p 8 8192)
      (V16RankRead.sample c.prime (show 13 ≤ 32 by decide) e 15 (b.second w)))
      (present (s₂ (c:=c) j u)) HybridLocal.last h₂

end CST2.V16RankListed
