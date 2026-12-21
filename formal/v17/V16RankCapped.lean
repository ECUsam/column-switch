import V16RankRead
import V16TailCut
import V16TailDigits

/-! The 126-word construction. Timeout and a bad complete code share
one setup budget. No joint independence is assumed across the two
tables. Even the timeout branch may retain its entire docket. -/
open scoped Classical
noncomputable section
namespace CST2.V16RankCapped
open DualRegister DualJournal V16Parse V16RankComplete ProductAverage
open V16RankRead (long)
export V16RankRead (input)
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000

/-- Each strided point uses exactly the exponent in the length-n
mother table. Both offsets share the verified length-65536 root. -/
theorem progression (F : Type) [Field F] {p n s : ℕ}
    (hp : p = 2013265921 ∨ p = 2130706433) (hs : s*n = 65536) (i : Fin n) :
    V16Rank.points F p s n i =
      ((HybridJohnson.base p : F) ^ ((p-1)/n)) ^ i.val := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hmul : (p-1)/65536 * s * n = p-1 := by
    rw [Nat.mul_assoc,hs]
    rcases hp with rfl | rfl <;> decide +kernel
  have he : (p-1)/65536 * s = (p-1)/n :=
    (Nat.mul_div_cancel _ hn).symm.trans (congrArg (fun x : ℕ => x/n) hmul)
  rw [V16Rank.points,HybridJohnson.root,← pow_mul,← Nat.mul_assoc,he,pow_mul]

variable {Spec F K Ω : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Fintype Ω] [Nonempty Ω] [Algebra F K] {p t : ℕ} [CharP F p]
  {c : Config Spec F K p} (j : Ω → Journal Spec) (x : Ω → Input c t)
  (e : Fin p × Fin p ≃ F) (s : Blocks Ω)

omit [Algebra F K] [CharP F p] in
theorem timeout (c : Config Spec F K p) (e : Fin p × Fin p ≃ F) (s : Blocks Ω) :
    prob (long c e s) < 1/2^169 := by
  have h₁ := V16TailCut.batch c.prime (show 15 ≤ 32 by decide) e (show 19 ≤ 126 by decide)
  have h₂ := V16TailCut.batch c.prime (show 13 ≤ 32 by decide) e (show 15 ≤ 126 by decide)
  have h := V16Rank.combine ((s.first_uniform _).trans_le h₁)
    ((s.second_uniform _).trans_le h₂) (C:=long c e s) (fun _ => id)
  rw [show (2:ℕ)^15 = 32768 by decide, show (2:ℕ)^13 = 8192 by decide,
    Nat.cast_ofNat,Nat.cast_ofNat] at h
  exact h.trans_lt HybridLocalSetup.overflow

theorem charge {bad : Ω → Prop} (h : ∀ w, ¬ long c e s w → Fits e s x w)
    (cover : ∀ w, bad w → long c e s w ∨ (output (j w) (x w)).code) :
    prob bad < 1/2^169 + 1/2^255 := by
  have h₁ := timeout c e s
  refine lt_of_le_of_lt (V16Rank.combine (A:=long c e s) (C:=bad)
    le_rfl (V16RankComplete.sharp j x e s) ?_)
    (add_lt_add_of_lt_of_le h₁ le_rfl)
  intro w hw
  by_cases hlong : long c e s w
  · exact Or.inl hlong
  · exact Or.inr ⟨h w hlong,(cover w hw).resolve_left hlong⟩

theorem certified (h : ∀ w, ¬ long c e s w → Fits e s x w) :
    prob (fun w => (output (j w) (x w)).code) ≤ 14/2^160 :=
  (charge j x e s (bad:=fun w => (output (j w) (x w)).code)
    h (fun _ => Or.inr)).le.trans (by decide +kernel)

theorem generated (c : Config Spec F K p) (e : Fin p × Fin p ≃ F) (s : Blocks Ω)
    (h : Ω → Streams K) (entries : Ω → List (Wire F K t))
    (extras : Ω → Fin t → List Prop) :
    prob (fun w => (output (j w) (input c e s h entries extras w)).code) ≤ 14/2^160 :=
  certified j _ e s (V16RankRead.fits c e s h entries extras)

theorem physical (c : Config Spec F K p) (s : Blocks Ω)
    (h : Ω → Streams K) (entries : Ω → List (Wire F K t))
    (extras : Ω → Fin t → List Prop) :
    let e := V16TailDigits.digits c
    prob (fun w => long c e s w ∨
      (output (j w) (input c e s h entries extras w)).code) < 1/2^169 + 1/2^255 :=
  charge j _ (V16TailDigits.digits c) s
    (V16RankRead.fits c _ s h entries extras) (fun _ => id)

end CST2.V16RankCapped
