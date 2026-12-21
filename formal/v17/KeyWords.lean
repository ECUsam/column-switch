import KeyRefine
import LimbRate

/-! Canonical squeeze enumeration for one key. A key which cannot
finish the absorption has zero slots. Split each rate block without
any padding between rejection draws. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.KeyWords
open FramedKey StreamFramed PermPath StreamGroup
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

def size (l : Label) (t : ℕ) (k : Key) := t+1-(PadKey.padded l k).length

theorem fits (l : Label) (t : ℕ) (k : Key) (i : ℕ) :
    (PadKey.reversePath l (k,i)).length ≤ t ↔ i < size l t k := by
  simp only [PadKey.reversePath,List.length_append,List.length_replicate,size]
  omega

variable {l : Label} {t : ℕ} {J : Type}
    (group : Address l t → J) (j : J) (k : Key)

def Own := ∀ i : Address l t, group i = j ↔ i.val.1 = k

def addr (i : Fin (size l t k)) : Address l t :=
  ⟨(k,i.val),(fits l t k _).mpr i.isLt⟩

def order (h : Own group j k) : Fin (size l t k) ≃ Cell group j where
  toFun i := ⟨addr k i,(h _).mpr rfl⟩
  invFun x := ⟨x.val.val.2,by
    apply (fits _ _ _ _).mp
    rw [← (h _).mp x.property]
    exact x.val.property⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext ((h _).mp x.property).symm rfl))

variable {Y T : J → Type}
    (read : ∀ j, Y j ≃ (Cell group j → PadKey.Block) × T j)

def blocks [Unique (T j)] (h : Own group j k) :
    Y j ≃ (Fin (size l t k) → PadKey.Block) where
  toFun u i := (read j u).1 (order group j k h i)
  invFun v := (read j).symm ((fun i => v ((order group j k h).symm i)),default)
  left_inv u := by
    apply (read j).injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (funext fun i => congrArg (read j u).1 (Equiv.apply_symm_apply _ i))
      (Subsingleton.elim _ _)
  right_inv v := by
    funext i
    simp only [Equiv.apply_symm_apply,Equiv.symm_apply_apply]

def limbs (d m : ℕ) (h : m*d = 168) : PadKey.Block ≃ (Fin m → Fin (256^d)) :=
  ((Equiv.arrowCongr (finCongr h.symm) (Equiv.refl FramedKey.Byte))).trans
    (LimbRate.flatten m (LimbRate.digits 256 d)).symm

def bear : PadKey.Block ≃ (Fin 42 → Fin (2^32)) := limbs 4 42 (by decide)
def gold : PadKey.Block ≃ (Fin 21 → Fin (2^64)) := limbs 8 21 (by decide)

theorem little (d m : ℕ) (h : m*d = 168) (u : PadKey.Block) (i : Fin m) (b : Fin d) :
    LimbRate.digits 256 d (limbs d m h u i) b =
      u (finCongr h (finProdFinEquiv (i,b))) := by
  change LimbRate.digits 256 d ((LimbRate.digits 256 d).symm
    (fun j => u (finCongr h (finProdFinEquiv (i,j))))) b = _
  rw [Equiv.apply_symm_apply]

def words [Unique (T j)] (h : Own group j k)
    {W : Type} {m : ℕ} (e : PadKey.Block ≃ (Fin m → W)) :
    Y j ≃ (Fin (size l t k * m) → W) :=
  (blocks group j k read h).trans (LimbRate.flatten _ e)

theorem lookup [Unique (T j)] (h : Own group j k)
    {W : Type} {m : ℕ} (e : PadKey.Block ≃ (Fin m → W))
    (u : Y j) (i : Fin (size l t k)) (b : Fin m) :
    words group j k read h e u (finProdFinEquiv (i,b)) =
      e ((read j u).1 (order group j k h i)) b :=
  LimbRate.in_order e (blocks group j k read h u) i b

end CST2.KeyWords
#print axioms CST2.KeyWords.fits
#print axioms CST2.KeyWords.little
#print axioms CST2.KeyWords.lookup
