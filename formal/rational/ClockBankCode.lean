import PrefixJournal
import JournalWire

/-! The distinguished external address stores the unused chronological
clock via a singleton family. Low-to-high splitting of a rate word
accounts for all 1344 bits, including the 256-bit gate digest. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Clock.Bank
open Prefix Journal.Wire
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

abbrev High := Fin (2^1088)

def ratePair : Rate ≃ Digest × High :=
  (finCongr (show 2^1344 = 2^1088 * 2^256 by decide +kernel)).trans
    (finProdFinEquiv.symm.trans (Equiv.prodComm _ _))

theorem ratePair_low (r : Rate) : (ratePair r).1.val = r.val % 2^256 := rfl

variable {U : Type} (u : U) (aux : Address U → Type)

abbrev Vault (i : Address U) := Subtype (fun _ : Unit => i = Address.external u) → Coins

def reserve : (∀ i, Vault u i) ≃ Coins where
  toFun w := w (.external u) ⟨(),rfl⟩
  invFun q _ _ := q
  left_inv w := by
    funext i h
    rcases h with ⟨⟨⟩,rfl⟩
    rfl
  right_inv _ := rfl

scoped instance vaultFinite (i : Address U) : Fintype (Vault u i) := by
  by_cases h : i = .external u
  · exact Fintype.ofEquiv Coins
      ⟨fun v _ => v, fun g => g ⟨(),h⟩, fun _ => rfl, by
        intro g
        funext x
        exact congrArg g (Subsingleton.elim _ _)⟩
  · exact Fintype.ofEquiv Unit
      ⟨fun _ x => False.elim (h x.property), fun _ => (), fun _ => rfl, by
        intro g
        funext x
        exact False.elim (h x.property)⟩

abbrev Public (i : Address U) := Digest × (aux i × High)
abbrev supplement (i : Address U) := (aux i × High) × Seed × Vault u i

scoped instance choicesNonempty {D : Type} : Nonempty (Choices D) :=
  ⟨fun v => Classical.choice (show Nonempty (↥v.val) from v.property.to_subtype)⟩

end RationalSwitch.Clock.Bank
