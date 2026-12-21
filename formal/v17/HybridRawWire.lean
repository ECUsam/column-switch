import HybridRawLinks
import FramedKey

/-!
CST3 byte packing for the shared-function work count. The address below
ranges over all 30-byte strings. Disjointness of first-block types thus
does not depend on additional address restrictions. Length fields are
the eight big-endian bytes for 240, 496 and 512 bits.
-/
open scoped Classical
noncomputable section
namespace CST2.HybridRawWire
open HybridRaw FramedKey

abbrev Bytes (n : ℕ) := {xs : List Byte // xs.length = n}
abbrev Digest := Bytes 32
abbrev Block := Bytes 64
abbrev Work := Digest × Fin (256^8)
abbrev Raw := Digest × Block

def block62 (xs : List Byte) (h : xs.length = 62) (a b : Byte) : Block :=
  ⟨xs ++ [a,b], by simp [h]⟩

def mark (v : Block) := v.val.drop 62

theorem mark62 (xs : List Byte) (h : xs.length = 62) (a b : Byte) :
    mark (block62 xs h a b) = [a,b] := List.drop_left' h

def start (w : Work) : Block :=
  block62 (w.1.val ++ (le 8 w.2.val ++ List.replicate 22 0))
    (by simp [w.1.property, le_length]) 0 0

def endBlock : Block :=
  block62 (128 :: List.replicate 61 0) (by decide) 2 0

def level (a : Bytes 30) : Block :=
  block62 (a.val ++ 128 :: List.replicate 31 0) (by simp [a.property]) 0 240

def wrapper (a : Bytes 30) (d : Digest) : Block :=
  block62 (a.val ++ d.val) (by simp [a.property,d.property]) 128 0

def wrapEnd : Block :=
  block62 (List.replicate 62 0) (by decide) 1 240

theorem work_bytes (w : Work) :
    (start w).val = w.1.val ++ (le 8 w.2.val ++ List.replicate 24 0) := by
  simp only [start, block62, List.append_assoc]
  rfl

theorem start_inj : Function.Injective start := by
  intro w v eq
  have h := congrArg Subtype.val eq
  rw [work_bytes, work_bytes] at h
  obtain ⟨hc, ht⟩ := List.append_inj h (w.1.property.trans v.1.property.symm)
  have hu := List.append_inj ht ((le_length 8 _).trans (le_length 8 _).symm)
  exact Prod.ext (Subtype.ext hc) (Fin.ext (le_inj w.2.isLt v.2.isLt hu.1))

theorem distinguish (a b : Bytes 30) (d : Digest) (w : Work) :
    level a ≠ wrapper b d ∧ level a ≠ start w ∧ wrapper b d ≠ start w ∧
    wrapEnd ≠ endBlock := by
  have h : ∀ x y, mark x ≠ mark y → x ≠ y :=
    fun _ _ h₁ h₂ => h₁ (congrArg mark h₂)
  refine ⟨h _ _ ?_,h _ _ ?_,h _ _ ?_,h _ _ ?_⟩ <;>
    simp only [level, wrapper, start, wrapEnd, endBlock, mark62] <;> decide

def layout (iv : Digest) : Layout Digest Block where
  iv := iv
  pad := endBlock
  first := fun b => ∃ w, start w = b
  separate := by
    rintro ⟨w, he⟩
    have h := congrArg mark he
    simp only [start,endBlock,mark62] at h
    exact (by decide : ([0,0] : List Byte) ≠ [2,0]) h

variable (iv : Digest) (C : Raw → Digest) (log : List Raw)

def arrival {S B : Type} (l : List (S × B)) (x : S × B) := l.idxOf x

theorem raw_count : D (layout iv) C log ≤ M (layout iv) C log :=
  D_le_M (layout iv) C log

/-- The actual key (challenge, nonce) of a recognized completion is
uniquely recoverable, not just its intermediate state. -/
theorem recover (ok : Clear (layout iv) C log) {y : Raw}
    (hy : y ∈ finals (layout iv) C log) :
    ∃! w, (iv, start w) ∈ log ∧ arrival log (iv, start w) < arrival log y ∧
      (C (iv, start w),endBlock) = y := by
  obtain ⟨x, ⟨hx, hf, ht, he⟩, hu⟩ := unique_first (layout iv) C ok hy
  obtain ⟨w, hw⟩ := hf.2
  have eq : (iv, start w) = x := Prod.ext hf.1.symm hw
  refine ⟨w, ?_, ?_⟩
  · dsimp only
    rw [eq]
    exact ⟨hx,ht,he⟩
  · rintro v ⟨hv, hlt, hvy⟩
    have hvx := hu (iv,start v) ⟨hv, ⟨rfl, v, rfl⟩, hlt, hvy⟩
    exact start_inj (congrArg Prod.snd (hvx.trans eq.symm))

end CST2.HybridRawWire
