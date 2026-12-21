import V16Rank
import V16ParseSplit
import CodeSimultaneous
import ActualPoints

/-! Eight scalar channels form one centered leaf in the first fold.
A whole-leaf match on a mask becomes a simultaneous match for all
eight channels, at the same physical index. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16RankOctet
open V16Parse V16Rank Tensor DualEndPort
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

abbrev Branch := Bool × Bool × Bool
abbrev Octet (K : Type) := ((K × K) × (K × K)) × ((K × K) × (K × K))

variable {K F : Type} {b k n T L Z : ℕ} (e : Fin k ≃ Word Bool b)

def columns (x : Twins K (b+2)) (j : Fin k) (u : Branch) : K :=
  bit u.1 x (u.2.1,u.2.2,e j)

theorem inject : Function.Injective (columns (K:=K) e) := by
  intro x y h
  refine Prod.ext ?_ ?_
  · funext w
    change Bool × Bool × Word Bool b at w
    obtain ⟨u,v,w⟩ := w
    obtain ⟨i,rfl⟩ := e.surjective w
    exact congrFun (congrFun h i) (false,u,v)
  · funext w
    change Bool × Bool × Word Bool b at w
    obtain ⟨u,v,w⟩ := w
    obtain ⟨i,rfl⟩ := e.surjective w
    exact congrFun (congrFun h i) (true,u,v)

def leaves (z : Octet K) (u : Branch) := bit u.2.2 (bit u.2.1 (bit u.1 z))

variable [Field K] [Field F] [Algebra F K] (D : Fin n → Fin k → F)

def packet (K : Type) [Field K] [Algebra F K] (e : Fin k ≃ Word Bool b)
    (D : Fin n → Fin k → F) (i : Fin n) : Twins K (b+2) →ₗ[K] Octet K :=
  let g := up (up (lift K e D)) i
  g.prodMap g

theorem agree (x : Twins K (b+2)) (i : Fin n) :
    CodeProject.encode D (columns e x) i = leaves (packet K e D i x) := by
  funext u
  obtain ⟨a,b,c⟩ := u
  simp only [CodeProject.encode,Finset.sum_apply,Pi.smul_apply]
  cases a <;> cases b <;> cases c <;> rfl

variable [Fintype K]

/- Keep the function-space enumeration used by the general
interleaving theorem, whose channel type is only known to be finite. -/
local instance channelEq : DecidableEq Branch := fun _ _ => Classical.propDecidable _

theorem listed (h : CodeSimultaneous.bounds D (Branch → K) Z T L)
    (m : Finset (Fin n)) : ActualPoints.ListBound (packet K e D) m T L := by
  intro y
  refine le_trans ?_ (h.2.1 (fun i => i ∈ m) (leaves ∘ y)).le
  refine card_le_card_of_injOn (columns e) ?_ (inject e).injOn
  intro x hx
  refine CodeProject.mem_candidates.mpr ((mem_filter.mp hx).2.trans (card_le_card ?_))
  intro i hi
  let _ : DecidableEq (Fin n) := fun _ _ => Classical.propDecidable _
  let _ : DecidableEq (Octet K) := fun _ _ => Classical.propDecidable _
  obtain ⟨hm,he⟩ := (mem_filter.mp hi).2
  exact CodeProject.mem_hits.mpr ⟨hm,(agree e D x i).trans (congrArg leaves he)⟩

end CST2.V16RankOctet
