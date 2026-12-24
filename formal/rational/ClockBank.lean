import CheckedVisible
import PrefixJournal

/-! Decompose the joint tape into the shared part, one private seed
per address, and a clock-indexed reserve. The visible key reply uses
the seed rate. Other visible replies are independent of that rate. -/
noncomputable section
namespace RationalSwitch.Clock

variable {I : Type} {A S V : I → Type} {spec : Journal.Layout A}

structure Channels (spec : Journal.Layout A) (S V : I → Type) where
  vis : Wire.Visible spec V
  vault : I → Type
  reserve : (∀ i, vault i) ≃ Prefix.Coins
  unpack : ∀ i, A i ≃ S i × Prefix.Seed × vault i
  see : ∀ i, S i → Prefix.Rate → V i
  key : ∀ i a, vis.read i a = see i (unpack i a).1 (unpack i a).2.1.1
  plain : ∀ i, ¬ (spec.code i).isKey → ∀ s r r', see i s r = see i s r'

namespace Channels

variable (ch : Channels spec S V)

def pool : (∀ i, A i) ≃ (∀ i, S i) × (I → Prefix.Seed) × Prefix.Coins where
  toFun w := ⟨fun i => (ch.unpack i (w i)).1, fun i => (ch.unpack i (w i)).2.1,
    ch.reserve fun i => (ch.unpack i (w i)).2.2⟩
  invFun p i := (ch.unpack i).symm (p.1 i, p.2.1 i, ch.reserve.symm p.2.2 i)
  left_inv w := by funext i; simp
  right_inv p := by simp

theorem shared (w : ∀ i, A i) (i : I) : (ch.pool w).1 i = (ch.unpack i (w i)).1 := rfl

theorem seed (w : ∀ i, A i) (i : I) : (ch.pool w).2.1 i = (ch.unpack i (w i)).2.1 := rfl

end Channels
end RationalSwitch.Clock
