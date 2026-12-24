import ClockBank
import ClockBankCode

/-! Concrete mixed channels on raw, permutation, gate and work addresses.
On a key the visible word is the rate returned by the permutation.
An involution exchanges this rate and the independent padding rate.
Auxiliary coordinates and the private capacity choices are retained. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Clock.Bank
open Prefix Journal.Wire
set_option exponentiation.threshold 2048
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {U : Type} (u : U) (aux : Address U → Type)

abbrev Storage (i : Address U) := Public aux i × Seed × Vault u i

def exchange (i : Address U) (x : Storage u aux i) : Storage u aux i :=
  (((ratePair x.2.1.1).1, x.1.2.1, (ratePair x.2.1.1).2),
    (ratePair.symm (x.1.1,x.1.2.2), x.2.1.2), x.2.2)

theorem twice (i : Address U) (x : Storage u aux i) :
    exchange u aux i (exchange u aux i x) = x := by
  simp [exchange]

def arrange (i : Address U) : Equiv.Perm (Storage u aux i) :=
  if (decode i).isKey then Function.Involutive.toPerm _ (twice u aux i) else Equiv.refl _

def visible : Wire.Visible (layout (supplement u aux)) (Public aux) where
  rest i := Seed × Vault u i
  finite _ := inferInstance
  split _ := (Equiv.prodAssoc _ _ _).symm
  word _ a := a.1
  correct _ _ := rfl

def reply (i : Address U) (s : Public aux i) (r : Rate) : Public aux i :=
  if (decode i).isKey then ((ratePair r).1, s.2.1, (ratePair r).2) else s

theorem reply_key (i : Address U) (key : (decode i).isKey) (s : Public aux i) (r : Rate) :
    (reply aux i s r).1.val = r.val % 2^256 := by
  rw [reply, ite_eq_left key]
  exact ratePair_low r

theorem reply_rate (i : Address U) (key : (decode i).isKey) (s : Public aux i) (r : Rate) :
    ratePair.symm ((reply aux i s r).1, (reply aux i s r).2.2) = r := by
  rw [reply, ite_eq_left key]
  exact ratePair.symm_apply_apply r

def channels : Channels (layout (supplement u aux)) (Public aux) (Public aux) where
  vis := visible u aux
  vault := Vault u
  reserve := reserve u
  unpack i := ((visible u aux).split i).trans (arrange u aux i)
  see := reply aux
  key i a := by
    by_cases h : (decode i).isKey
    · simp only [arrange, ite_eq_left h, reply]
      let p := (visible u aux).read i a
      change p = ((ratePair (ratePair.symm (p.1,p.2.2))).1, p.2.1,
        (ratePair (ratePair.symm (p.1,p.2.2))).2)
      rw [Equiv.apply_symm_apply]
    · simp only [arrange, ite_eq_right h, reply]
      rfl
  plain i h s r r' := by
    change ¬ (decode i).isKey at h
    simp only [reply, ite_eq_right h]

end RationalSwitch.Clock.Bank
