import ExposureCells

/-! Lift a displacement in the affine output direction back through
the tensor and the linear seed map. The resulting translation changes
one seed row only and preserves every earlier physical output. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ExposureHistory
open Tensor TensorMask TensorImage
set_option maxHeartbeats 2700000
set_option maxRecDepth 6500

variable {m n : ℕ}

theorem time_eq (s : Word Bool n) (i : Fin (m*2^n)) :
    i.val = TensorOrder.rank s (slot m s i).2 + 2^n * (slot m s i).1.val := by
  have e := congrArg Fin.val ((slot m s).symm_apply_apply i).symm
  exact e

theorem before (s : Word Bool n) (i j : Fin (m*2^n)) (h : (slot m s j).1 = (slot m s i).1) :
    earlier s (slot m s i).2 (slot m s j).2 ↔ j.val < i.val := by
  rw [TensorOrder.before,time_eq s j,time_eq s i,h,Nat.add_lt_add_iff_right]

variable {F S V Ω : Type} [Field F] [AddCommGroup S] [Module F S]
  [AddCommGroup V] [Module F V] (e : Ω ≃ Rows S m n)
  (L : Word Bool n → S →ₗ[F] V) (U : Word Bool n → Submodule F V)

theorem agrees (s : Word Bool n) (i : Fin (m*2^n)) (x y : Ω)
    (h : (history e L s i.val).r x y) (a : Word Bool n)
    (ha : earlier s (slot m s i).2 a) :
    out e L (slot m s i).1 a x = out e L (slot m s i).1 a y := by
  let j := (slot m s).symm ((slot m s i).1,a)
  have he : slot m s j = ((slot m s i).1,a) := (slot m s).apply_symm_apply _
  have hj : j.val < i.val := (before s i j (by rw [he])).mp (by rw [he]; exact ha)
  have hh := h j hj
  rwa [he] at hh

theorem support (odd : (2:F) ≠ 0) (hrange : ∀ j, LinearMap.range (L j) = U j)
    (s : Word Bool n) (i : Fin (m*2^n)) (x y : Ω) (h : (history e L s i.val).r x y) :
    out e L (slot m s i).1 (slot m s i).2 y - out e L (slot m s i).1 (slot m s i).2 x ∈
      direction U (slot m s i).2 s := by
  let seed := fun x j => L j (e x (slot m s i).1 j)
  apply (TensorImage.image odd U _ s _).mp
  refine ⟨seed y-seed x,?_,?_,TensorImage.sub _ _ _⟩
  · intro j
    rw [← hrange]
    exact ⟨e y (slot m s i).1 j - e x (slot m s i).1 j,map_sub _ _ _⟩
  · intro a ha
    rw [TensorImage.sub]
    exact sub_eq_zero.mpr (agrees e L s i x y h a ha).symm

def translate (d : Rows S m n) : Ω ≃ Ω where
  toFun x := e.symm (e x + d)
  invFun y := e.symm (e y - d)
  left_inv x := by simp
  right_inv y := by simp

theorem translated (d : Rows S m n) (j : Fin m) (a : Word Bool n) (y : Ω) :
    out e L j a (translate e d y) =
      out e L j a y + encode (fun b => L b (d j b)) a := by
  have he : e (translate e d y) = e y + d := e.apply_symm_apply _
  rw [out,he,out,← TensorUniform.add]
  congr 1
  funext b
  simp only [Pi.add_apply,map_add]

theorem adjustment (odd : (2:F) ≠ 0) (hrange : ∀ j, LinearMap.range (L j) = U j)
    (s : Word Bool n) (i : Fin (m*2^n)) (v : V) (hv : v ∈ direction U (slot m s i).2 s) :
    ∃ t : Ω ≃ Ω, ∀ y, (history e L s i.val).r y (t y) ∧
      out e L (slot m s i).1 (slot m s i).2 (t y) =
        out e L (slot m s i).1 (slot m s i).2 y + v := by
  obtain ⟨d,hd,hs,hz⟩ := (TensorImage.image odd U _ _ _).mpr hv
  have lift (j : Word Bool n) : ∃ u, L j u = d j := by
    have h := hd j
    rw [← hrange] at h
    exact h
  choose u hu using lift
  let r := (slot m s i).1
  let delta : Rows S m n := fun j => if j = r then u else 0
  have same (j : Fin m) (hj : j = r) : (fun b => L b (delta j b)) = d := by
    funext b
    simpa only [delta,ite_eq_left hj] using hu b
  refine ⟨translate e delta,?_⟩
  intro y
  constructor
  · intro k hk
    rw [translated]
    by_cases he : (slot m s k).1 = r
    · rw [same _ he,hs _ ((before s i k he).mpr hk),add_zero]
    · have hn : ∀ b, L b (delta (slot m s k).1 b) = 0 := by
        intro b
        simp [delta,he]
      rw [(TensorImage.vanish _).mpr hn,add_zero]
  · rw [translated,same _ rfl,hz]

end CST2.ExposureHistory
#print axioms CST2.ExposureHistory.time_eq
#print axioms CST2.ExposureHistory.before
#print axioms CST2.ExposureHistory.agrees
#print axioms CST2.ExposureHistory.support
#print axioms CST2.ExposureHistory.translated
#print axioms CST2.ExposureHistory.adjustment
