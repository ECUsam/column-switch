import StreamBuild

/-! Root law for a complete raw program. Registered paths may be
chosen before execution as any finite injective family. The permutation
and the simulator are compared for all tests of the same terminal output. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.StreamGlobal
open StreamAssign StreamDraw OnlineCells OnlineLoss PermLog PermProgram PermCells
set_option maxHeartbeats 3300000
set_option maxRecDepth 6400

variable {W R D I U : Type} [Fintype D]

def factor : World I R D U ≃ (I → R) × ((I → Bank D) × U) where
  toFun w := (fun i => (w.1 i).1,fun i => (w.1 i).2,w.2)
  invFun v := (fun i => (v.1 i,v.2.1 i),v.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype R] [Fintype I]

theorem marginal [Fintype U] [Nonempty U] (f : (I → R) → ℚ) :
    (∑ w : World I R D U, f (fun i => (w.1 i).1)) / Fintype.card (World I R D U) =
      (∑ v, f v) / Fintype.card (I → R) := by
  let A := (I → Bank D) × U
  let e : World I R D U ≃ (I → R) × A := factor
  have h : (0 : ℚ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  have eq : (∑ w : World I R D U, f (fun i => (w.1 i).1)) =
      ∑ v : (I → R) × A, f v.1 := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [eq,Fintype.card_congr e,Fintype.card_prod,Fintype.sum_prod_type,Nat.cast_mul]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  rw [mul_comm (Fintype.card (I → R) : ℚ),mul_div_mul_left _ _ h.ne']

variable [Zero R] [Zero D] [Nonempty W] {t : ℕ} {path : I → List R}
  (mix : R → R ≃ R)
  (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
  (ht : t ≤ 2^128) (inj : Function.Injective path) (nz : ∀ i, path i ≠ [])

include hr hd ht inj nz in
theorem uniform (c : Program (R × D) W) :
    ∃ n : ℕ, 0 < n ∧ ∃ out : World I R D (Fin n) → W,
      ∃ logs : World I R D (Fin n) → Log R D,
      RawTrace.Run mix t out logs ∅ c univ ∧
      (∀ w i z, Trace mix (logs w) z (path i) → z.1 = (w.1 i).1) ∧
      (∀ w, PermSteps.Later mix ∅ (logs w)) ∧
      ∀ bad : W → Prop, PermBridge.mass t c bad ≤
        ProductAverage.prob (fun w => bad (out w)) +
        (∑ w, WorkBudget.sponge t (logs w).card) / Fintype.card (World I R D (Fin n)) := by
  obtain ⟨n,hn,b⟩ := StreamBuild.build hr hd ht inj c (initial mix)
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have e : ((univ : Finset (I → Slot R D)) ×ˢ (univ : Finset (Fin n))) = univ := by
    ext w
    simp
  have rec0 := StreamAssign.empty (D:=D) (U:=Fin n) (mix:=mix) nz
  have h := b (Fin n) univ univ (by simp) (by rw [e]; exact rec0)
  rw [e] at h
  obtain ⟨out,logs,r,fix⟩ := h
  obtain ⟨d,home,eq⟩ := RawBuild.joint r
  refine ⟨n,hn,out,logs,r,fun w => fix w (mem_univ _),
    fun w => (final_log home (mem_univ w)).1,?_⟩
  intro bad
  rw [eq]
  exact transfer d out (fun w => (logs w).card) bad (realize (certify home))

end CST2.StreamGlobal
#print axioms CST2.StreamGlobal.marginal
#print axioms CST2.StreamGlobal.uniform
