import ReverseChain
import HonestEnd

/-! The disclosed terminal vector is fixed before the last sample.
The last batch uses fresh independent coefficients. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ReverseEnd
open ReverseBatch ReverseChain HonestRun HonestEnd HonestBatch Tensor
set_option maxHeartbeats 1600000
variable {E Y : Type} [Field E] {n s : ℕ} (a : State E Y n) (T : ℕ)
  (x : Y) (d : Fin s → Fin n)

def miss := (support a x).card < T ∧ ∀ i, d i ∈ support a x

def total (η : Fin s → E) :=
  a.delta x + ∑ i, a.residual x (d i) * η i

def cancel (η : Fin s → E) :=
  (a.delta x ≠ 0 ∨ (a.residual x ∘ d) ≠ 0) ∧ total a x d η = 0

theorem sampling (hn : 0 < n) :
    ProductAverage.prob (miss (s:=s) a T x) ≤ (((T-1:ℕ):ℚ)/n)^s :=
  OldSample.bound T s _ hn

theorem transfer {α : Type} (p : α → Prop) {c : ℚ} {i j : Fintype α}
    (h : @ProductAverage.prob α i p ≤ c) : @ProductAverage.prob α j p ≤ c := by
  rw [Subsingleton.elim j i]
  exact h

theorem cancellation [Fintype E] :
    ProductAverage.prob (cancel a x d) ≤ 1 / (Fintype.card E : ℚ) := by
  by_cases hu : a.residual x ∘ d = 0
  · have hz : ∀ i, a.residual x (d i) = 0 := fun i => congrFun hu i
    have hf : cancel a x d = fun _ => False := by
      funext η
      simp [cancel,hu,total,hz]
    rw [hf]
    simp [ProductAverage.prob]
  · have he : cancel a x d = fun y => a.delta x + ∑ i, (a.residual x ∘ d) i * y i = 0 := by
      funext y
      apply propext
      exact ⟨fun h => h.2,fun h => ⟨.inr hu,h⟩⟩
    rw [he]
    exact transfer _ (Batch28.independent (a.delta x) (a.residual x ∘ d) hu)

theorem restore (η : Fin s → E) (hp : ∀ i, d i ∈ a.present)
    (hm : ¬miss a T x d) (hc : ¬cancel a x d η)
    (he : total a x d η = 0) : valid a T x := by
  have hz : a.delta x = 0 ∧ (a.residual x ∘ d) = 0 := by
    by_contra! h
    apply hc
    refine ⟨?_,he⟩
    by_cases e : a.delta x = 0
    · exact .inr (h e)
    · exact .inl e
  refine ⟨le_of_not_gt fun h => hm ⟨h,fun i => ?_⟩,hz.1⟩
  exact mem_filter.mpr ⟨hp i,congrFun hz.2 i⟩

section Final
variable {k : ℕ} (a' : State E (Vec E k) n) (x' w : Vec E k)
  (η : Fin s → E) (ν : E) (t : Word E k) (fs : List (Packet E))

def accepted :=
  (∀ i, d i ∈ a'.present) ∧ ordinary k t fs ∧
  checks fs ν (value k x' t * value k w t)

def fault := miss a' T x' d ∨ cancel a' x' d η ∨ ¬safe k x' w fs

theorem terminal (wire : total a' x' d η = dot w x' - ν)
    (hv : accepted d a' x' w ν t fs) (ok : ¬fault T d a' x' w η fs) :
    valid a' T x' := by
  have he := backward x' w t fs ν hv.2.1
    (of_not_not fun h => ok (.inr (.inr h))) hv.2.2
  exact restore a' T x' d η hv.1 (fun h => ok (.inl h)) (fun h => ok (.inr (.inl h)))
    (wire.trans (sub_eq_zero.mpr he.symm))

/-- Closing a path adds only its explicit terminal checks and faults. -/
def finish {X : Type} {src : X → Prop} (p : Leg src (valid a' T))
    (wire : total a' x' d η = dot w x' - ν) : Leg src (fun _ : Unit => True) :=
  close p x' (accepted d a' x' w ν t fs) (fault T d a' x' w η fs)
    (terminal T d a' x' w η ν t fs wire)

end Final
end CST2.ReverseEnd
#print axioms CST2.ReverseEnd.transfer
#print axioms CST2.ReverseEnd.sampling
#print axioms CST2.ReverseEnd.cancellation
#print axioms CST2.ReverseEnd.restore
#print axioms CST2.ReverseEnd.terminal
