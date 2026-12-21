import DualPackRaw

/-! A root constructor with no abstract field-automorphism inputs. The
square root is the image of the quadratic symbol z in field.rs. Either
choice is valid when used consistently for packing and unpacking. -/
open scoped Classical
noncomputable section
namespace CST2.DualPackBear
open Tensor CST2.Bind RecordGeometry HeadValue DualHead DualPackDomain DualPackRaw
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {F K N : Type} [Field F] [Field K] [Algebra F K]
  [Fintype F] [Fintype K] {a b p : ℕ} [CharP F p]
  (hp : p = 2013265921 ∨ p = 2130706433)
  (hq : Fintype.card F = p^2) (z : F) (hz : z^2 = (nr p : F))
  (D : N → Word Bool b → F) (Y : N → Word Bool a → F)
  (T : ℕ) (anchors : MotherAnchor.Pair K a b) (keys : K × K)

def root : Root F K N a b where
  D := D
  Y := Y
  T := T
  z := anchors
  key := keys
  φ := phi (p:=p) F K
  ξ := algebraMap F K z
  hne := (anti hp F K z hz).2
  hξ := twice F K hq z
  hbase := twice F K hq

theorem trace_pair {L : Type} [Field L] (σ : L ≃+* L) (w c : L)
    (hc : w ^ 2 = c) (hσ : σ w = -w) (hne : σ w ≠ w) (x y : L) :
    read σ (dual₀ σ w) x y = (x + σ y) * (1 / 2) ∧
    read σ (dual₁ σ w) x y = (x - σ y) * (w / (2*c)) := by
  have hw : w ≠ 0 := fun h => hne (by rw [h, map_zero])
  have ht : (2:L) ≠ 0 := by
    intro h
    apply hne
    rw [hσ, neg_eq_iff_add_eq_zero, ← two_mul, h, zero_mul]
  have hd : dual₀ σ w = 1 / 2 := by
    rw [dual₀, hσ, show -w - w = -(2*w) by ring]
    field_simp
  have he : dual₁ σ w = w / (2 * c) := by
    rw [dual₁, hσ, sub_neg_eq_add, ← two_mul, ← hc]
    field_simp
  rw [hd, he, ← hc]
  simp only [HeadValue.read, map_mul, map_div₀, map_pow, map_ofNat, map_one, hσ, neg_sq, neg_div]
  constructor <;> ring

include hp hz in
theorem unpack (x y : K) :
    let φ := phi (p:=p) F K
    let ξ := algebraMap F K z
    read φ (dual₀ φ ξ) x y = (x + y ^ p) * (1 / 2) ∧
    read φ (dual₁ φ ξ) x y = (x - y ^ p) * (ξ / (2*(nr p:K))) := by
  exact trace_pair (phi (p:=p) F K) (algebraMap F K z) (nr p:K)
    (by rw [← map_pow, hz, map_natCast]) (anti hp F K z hz).1 (anti hp F K z hz).2 x y

variable [Fintype N]

theorem correct {L n m : ℕ}
    (o : Opening (root hp hq z hz D Y T anchors keys))
    (addr : N ↪ Fin n) (hl : ListBound F D T L) (hle : L < Fintype.card F)
    (ha : o.accept) (ok : ¬o.bad m) (x : FinishHead.Candidate F K b)
    (hx : ReverseBatch.valid (o.state addr) T x) :
    let r := root hp hq z hz D Y T anchors keys
    ReverseChain.correct r.W (fun X =>
      evaluate F K (message r hq z rfl X) (suffix o.s a o.t, o.u)) o.answer (o.run x) :=
  extracted _ hq z rfl o _ (o.correct addr hl hle ha ok x hx)

end CST2.DualPackBear
