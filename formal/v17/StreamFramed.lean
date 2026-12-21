import StreamGlobal
import StreamBound
import PermPath

/-! Concrete SHAKE-rate specialization. We preassign exactly the
framed (key, squeeze-index) pairs whose paths fit the budget. The bound
on path length holds for every reachable endpoint in the final log.
No assumption about which keys the program will query is required. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamFramed
open StreamDraw OnlineLoss PermLog PermProgram FramedKey PadKey PermPath
set_option maxHeartbeats 3700000
set_option maxRecDepth 6900

variable (l : Label) {t : ℕ}

def Address (l : Label) (t : ℕ) :=
  {a : Key × ℕ // (reversePath l a).length ≤ t}

def path (a : Address l t) := reversePath l a.val

theorem nonzero (a : Key × ℕ) : reversePath l a ≠ [] := by
  obtain ⟨b,q,_,h⟩ := final_nonzero l a.1
  simp [reversePath,h]

theorem injective : Function.Injective (path l (t:=t)) :=
  fun _ _ h => Subtype.ext (reversePath_inj l h)

def index (a : Address l t) : ↥(StreamBound.paths Block t) :=
  ⟨path l a,StreamBound.contains.mpr ⟨nonzero l _,a.property⟩⟩

instance (t : ℕ) : Fintype (Address l t) :=
  Fintype.ofInjective (index l) fun _ _ h => injective l (congrArg Subtype.val h)

abbrev Sample (l : Label) (t n : ℕ) := World (Address l t) Block Capacity (Fin n)

theorem independent {n : ℕ} (hn : 0 < n) (f : (Address l t → Block) → ℚ) :
    (∑ w : Sample l t n, f (fun i => (w.1 i).1)) / Fintype.card (Sample l t n) =
    (∑ v, f v) / Fintype.card (Address l t → Block) := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  exact StreamGlobal.marginal (U:=Fin n) (D:=Capacity) f

/-- A single uniform tape works simultaneously for all tests and all
actual framed stream positions, even after interleaved inverse calls. -/
theorem run {W : Type} [Nonempty W] (ht : t ≤ 2^128)
    (c : Program (Block × Capacity) W) :
    ∃ n : ℕ, 0 < n ∧ ∃ out : Sample l t n → W, ∃ logs : Sample l t n → Graph,
      RawTrace.Run xorRate t out logs ∅ c univ ∧
      (∀ w, PermSteps.Later xorRate ∅ (logs w) ∧ (logs w).card ≤ t) ∧
      (∀ w k j z, Trace xorRate (logs w) z (reversePath l (k,j)) →
        ∃ h : (reversePath l (k,j)).length ≤ t, z.1 = (w.1 ⟨(k,j),h⟩).1) ∧
      ∀ bad : W → Prop, PermBridge.mass t c bad ≤
        ProductAverage.prob (fun w => bad (out w)) +
        (∑ w, WorkBudget.sponge t (logs w).card) / Fintype.card (Sample l t n) := by
  obtain ⟨n,hn,out,logs,h,fix,later,transfer⟩ :=
    StreamGlobal.uniform xorRate rate_size capacity_size ht (injective l (t:=t))
      (fun a => nonzero l a.val) c
  obtain ⟨d,home,_⟩ := RawBuild.joint h
  have bd := fun w => StreamBound.limit home StreamBound.start (by simp) (mem_univ w)
  refine ⟨n,hn,out,logs,h,fun w => ⟨later w,(bd w).2⟩,?_,transfer⟩
  intro w k j z tr
  have b := ((bd w).1 _ _ tr).trans (bd w).2
  exact ⟨b,fix w ⟨(k,j),b⟩ z tr⟩

end CST2.StreamFramed
#print axioms CST2.StreamFramed.nonzero
#print axioms CST2.StreamFramed.injective
#print axioms CST2.StreamFramed.independent
#print axioms CST2.StreamFramed.run
