import LimbSampling
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Sum

/-! Concrete sampling from a uniform fixed-width word. Truncate to a whole
number of bits and, for a prime limb, reject the out-of-range residues. -/
open Finset
noncomputable section
namespace CST2.LimbWords
open LimbSampling
variable {m N b k : ℕ}

def below (m : ℕ) (x : Fin N) : Option (Fin m) :=
  if h : x.val < m then some ⟨x.val,h⟩ else none

theorem below_fair (hp : 0 < m) (hm : m ≤ N) (f : Fin m → ℚ) :
    mean (fun x : Fin N => ((below m x).map f).getD (mean f)) = mean f := by
  let g := fun x : Fin N => ((below m x).map f).getD (mean f)
  let e : Fin m ⊕ Fin (N-m) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hm))
  have hl (x : Fin m) : g (e (.inl x)) = f x := by
    have he : (e (.inl x)).val = x.val := rfl
    simp only [g,below,he,dite_eq_left x.isLt]
    rfl
  have hr (x : Fin (N-m)) : g (e (.inr x)) = mean f := by
    have he : (e (.inr x)).val = m + x.val := rfl
    simp only [g,below,he,dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
    rfl
  have hn : (N:ℚ) ≠ 0 := (Nat.cast_pos.mpr (hp.trans_le hm)).ne'
  have hc : (m:ℚ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
  have hs : ∑ x, f x = (m:ℚ) * mean f := by
    rw [mean,Fintype.card_fin,mul_div_cancel₀ _ hc]
  change mean g = _
  rw [mean,Fintype.card_fin,← Fintype.sum_equiv e (fun x => g (e x)) g (fun _ => rfl),
    Fintype.sum_sum_type]
  simp only [hl,hr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [hs,← add_mul,← Nat.cast_add,Nat.add_sub_of_le hm,mul_comm,mul_div_cancel_right₀ _ hn]

def residue (hp : 0 < m) (hm : m ≤ N) : Rule (Fin N) m :=
  ⟨below m,hp,below_fair hp hm⟩

def direct (hm : 0 < m) : Rule (Fin m) m :=
  ⟨some,hm,fun _ => rfl⟩

def discard {W H L : Type} [Fintype W] [Fintype H] [Nonempty H] [Fintype L]
    (e : W ≃ H × L) (r : Rule L m) : Rule W m where
  read x := r.read (e x).2
  pos := r.pos
  fair f := by
    let g := fun z : H × L => ((r.read z.2).map f).getD (mean f)
    change mean (fun x => g (e x)) = _
    rw [mean_reindex,mean_pair]
    change mean (fun _ : H => mean (fun x => ((r.read x).map f).getD (mean f))) = _
    rw [mean_const,r.fair]

def splitBits (h : k ≤ b) : Fin (2^b) ≃ Fin (2^(b-k)) × Fin (2^k) :=
  (finCongr (show 2^b = 2^(b-k) * 2^k by rw [← pow_add,Nat.sub_add_cancel h])).trans
    finProdFinEquiv.symm

theorem split_low (h : k ≤ b) (x : Fin (2^b)) :
    ((splitBits h x).2).val = x.val % 2^k := rfl

def masked (h : k ≤ b) (hp : 0 < m) (hm : m ≤ 2^k) : Rule (Fin (2^b)) m :=
  discard (splitBits h) (residue hp hm)

def dyadic (h : k ≤ b) : Rule (Fin (2^b)) (2^k) :=
  discard (splitBits h) (direct (Nat.two_pow_pos k))

theorem masked_read (h : k ≤ b) (hp : 0 < m) (hm : m ≤ 2^k) (x : Fin (2^b)) :
    (masked h hp hm).read x =
      if hl : x.val % 2^k < m then some ⟨x.val % 2^k,hl⟩ else none := rfl

theorem dyadic_read (h : k ≤ b) (x : Fin (2^b)) :
    (dyadic h).read x = some ⟨x.val % 2^k,Nat.mod_lt _ (Nat.two_pow_pos k)⟩ := rfl

def babyBear : Rule (Fin (2^32)) 2013265921 :=
  masked (show 31 ≤ 32 by decide) (by decide) (by decide)
def koalaBear : Rule (Fin (2^32)) 2130706433 :=
  masked (show 31 ≤ 32 by decide) (by decide) (by decide)
def goldilocks : Rule (Fin (2^64)) 18446744069414584321 :=
  residue (by decide) (by decide)

end CST2.LimbWords
#print axioms CST2.LimbWords.below_fair
#print axioms CST2.LimbWords.split_low
#print axioms CST2.LimbWords.masked_read
#print axioms CST2.LimbWords.dyadic_read
