import ClockBound

/-! Theorem 5.1 for one adaptive, finite, typed source program.
There are no separately chosen simulator, public strategy or tape
equivalence. A request is decoded from its observed prefix. The verifier
checks the corresponding public messages and answers when it opens a
book. This theorem does not identify an external byte implementation
with that verifier, nor derive the scalar list bound. -/
noncomputable section
open Finset
open scoped Classical
namespace RationalSwitch.Realized
open Wire Compose Prefix.Tower
open scoped RationalSwitch.Prefix.Tower RationalSwitch.Clock.Bank
set_option maxHeartbeats 4200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

variable {U O C : Type} [DecidableEq U] [Fintype U] (u : U) (k l c : Bool)
  (aux : Journal.Wire.Address U → Type)
  [∀ i, Fintype (aux i)] [∀ i, Nonempty (aux i)]
  (t : ℚ)
  (requests : Requests (Clock.Bank.Public aux) (Profile.Small k) (Base k) (Extension k) k l c)
  (q : Clock.Plan (Clock.Bank.Public aux)
    (Book (Profile.Small k) (Base k) (Extension k) (Journal.Wire.Address U) O C l c))

/-- A common finite adversary can interleave compression, permutation
and receipt queries in arbitrary order. Its terminal book can list many
openings per commitment. The budget guard retains the current book. -/
theorem theorem51 (D : Fin (headLen l) → CST2.Tensor.Word Bool 14 → Base k)
    (lists : CST2.ListBound (Base k) D (Head.T l) (Head.L l))
    (φ : Extension k ≃+* Extension k) (ξ : Extension k) (basis : Fin 6 → Extension k)
    (iv : Digest) (query : Journal.Wire.Address U → Merkle.Input)
    (roots : Journal.Wire.Address U → Bool → Option Digest)
    (lo : 1 ≤ t) (hi : t ≤ 2^128) :
    (∑ x, flag (Clock.transcript (Profile.code k l D lists φ ξ) (canonicalLayout basis)
        (Clock.Bank.channels u aux) t requests q x).Bad) /
        Fintype.card (Prefix.World × Tape (Clock.Bank.Public aux)) <
      522 / 1000 * t / 2^128 := by
  let ch := Clock.Bank.channels u aux
  let program := Clock.physical ch t q (Clock.start _)
  let m := Profile.machine l c (Clock.Bank.supplement u aux) program q.current t iv query roots
  let d := Profile.code k l D lists φ ξ
  let e := canonicalLayout basis
  have witness := Clock.corresponds d e ch t requests q m hi
  rw [← Clock.same_mass]
  exact Profile.bound k l c (Clock.Bank.supplement u aux) program q.current t iv query roots
    (Clock.split ch t q) (Clock.policy ch t requests q) (Clock.decoder d e ch requests)
    D lists φ ξ basis lo hi witness

end RationalSwitch.Realized

