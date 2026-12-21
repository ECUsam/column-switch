import DualHead
import DualPackDomain

/-! Recover the raw prime-field word from a packed root. The word is
determined by the matrix alone and hence common to all its openings.
The two raw symbols in each coefficient are the even and odd rows,
respectively. Values are evaluated over the full challenge field. -/
open scoped Classical
noncomputable section
namespace CST2.DualPackRaw
open Tensor CST2.Bind RecordGeometry HeadValue DualHead
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500

variable {F K N : Type} [Field F] [Field K] [Algebra F K] {a b p : ℕ}
  [CharP F p] (r : Root F K N a b)

def limb (F : Type) [Field F] (p : ℕ) [CharP F p] : ZMod p →+* F :=
  ZMod.castHom (dvd_refl p) F

def liftLimb (F K : Type) [Field F] [Field K] [Algebra F K] (p : ℕ) [CharP F p] :
    ZMod p →+* K :=
  (algebraMap F K).comp (limb F p)

theorem fixed [Fintype F] (d : ZMod p) : r.φ (liftLimb F K p d) = liftLimb F K p d := by
  let _ : NeZero p := ⟨(CharP.char_is_prime F p).ne_zero⟩
  rw [← ZMod.natCast_zmod_val d, map_natCast, map_natCast]

def combine (p : ℕ) [CharP F p] (z : F) (u : ZMod p × ZMod p) : F :=
  limb F p u.1 + z * limb F p u.2

variable [Fintype F] (hq : Fintype.card F = p^2)
  (z : F) (hz : algebraMap F K z = r.ξ)

include hz in
theorem injective : Function.Injective (combine p z) := by
  let _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hd (u : ZMod p × ZMod p) :
      digit r.φ (dual₀ r.φ r.ξ) (algebraMap F K (combine p z u)) = liftLimb F K p u.1 ∧
      digit r.φ (dual₁ r.φ r.ξ) (algebraMap F K (combine p z u)) = liftLimb F K p u.2 := by
    rw [combine, map_add, map_mul, hz]
    exact digits_pack r.φ r.ξ _ _ r.hne r.hξ (fixed r u.1) (fixed r u.2)
  intro u v h
  have h₁ := hd u
  rw [h] at h₁
  exact Prod.ext ((liftLimb F K p).injective (h₁.1.symm.trans (hd v).1))
    ((liftLimb F K p).injective (h₁.2.symm.trans (hd v).2))

def codec (r : Root F K N a b) (hq : Fintype.card F = p^2)
    (z : F) (hz : algebraMap F K z = r.ξ) : ZMod p × ZMod p ≃ F := by
  letI : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  exact Equiv.ofBijective (combine p z) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨injective r z hz, by rw [Fintype.card_prod, ZMod.card, hq, sq]⟩)

def pair (r : Root F K N a b) (hq : Fintype.card F = p^2)
    (z : F) (hz : algebraMap F K z = r.ξ)
    (X : MatrixMap F a b) (i : Word Bool a) (j : Word Bool b) : ZMod p × ZMod p :=
  (codec r hq z hz).symm (X (Pi.single j 1) i)

include hq hz in
theorem repack (X : MatrixMap F a b) (i : Word Bool a) (j : Word Bool b) :
    combine p z (pair r hq z hz X i j) = X (Pi.single j 1) i :=
  (codec r hq z hz).apply_symm_apply _

def message (r : Root F K N a b) (hq : Fintype.card F = p^2)
    (z : F) (hz : algebraMap F K z = r.ξ)
    (X : MatrixMap F a b) : Word Bool (a+1) → Word Bool b → ZMod p :=
  merge a (fun i j => (pair r hq z hz X i j).1) (fun i j => (pair r hq z hz X i j).2)

theorem exact_raw (X : MatrixMap F a b) :
    raw r.φ r.ξ X = fun i j => liftLimb F K p (message r hq z hz X i j) := by
  let u := fun i j => (pair r hq z hz X i j).1
  let v := fun i j => (pair r hq z hz X i j).2
  refine Eq.trans ?_ (merge_map (fun l j => liftLimb F K p (l j)) a u v).symm
  refine raw_pack r.φ r.ξ r.hne r.hξ _ _ (fun i j => fixed r (u i j))
    (fun i j => fixed r (v i j)) X ?_
  intro i j
  have h := congrArg (algebraMap F K) (repack r hq z hz X i j)
  rw [combine, map_add, map_mul, hz] at h
  exact h.symm

def evaluate (F K : Type) [Field F] [Field K] [Algebra F K] [CharP F p]
    (m : Word Bool (a+1) → Word Bool b → ZMod p) (point : Word K (a+1) × Word K b) : K :=
  parent (a+1) b (fun i j => liftLimb F K p (m i j)) point

theorem raw_read (o : Opening r) (X : MatrixMap F a b) :
    o.read X = evaluate F K (message r hq z hz X) (suffix o.s a o.t, o.u) := by
  rw [Opening.read, exact_raw r hq z hz X]
  rfl

variable [Fintype N]

theorem extracted (o : Opening r) (out : Option (MatrixMap F a b))
    (h : ReverseChain.correct r.W o.read o.answer out) :
    ReverseChain.correct r.W (fun X =>
      evaluate F K (message r hq z hz X) (suffix o.s a o.t, o.u)) o.answer out := by
  obtain ⟨X,hx,hw,hu,hv⟩ := h
  exact ⟨X,hx,hw,hu,(raw_read r hq z hz o X).symm.trans hv⟩

theorem common (o o' : Opening r) (x y : Option (MatrixMap F a b))
    (hx : ReverseChain.correct r.W o.read o.answer x)
    (hy : ReverseChain.correct r.W o'.read o'.answer y) :
    x = y ∧ ∃ X, r.W X ∧
      evaluate F K (message r hq z hz X) (suffix o.s a o.t, o.u) = o.answer ∧
      evaluate F K (message r hq z hz X) (suffix o'.s a o'.t, o'.u) = o'.answer :=
  ReverseChain.common (extracted r hq z hz o x hx) (extracted r hq z hz o' y hy)

end CST2.DualPackRaw
