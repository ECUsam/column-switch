import PermCoordinates

/-! Lift a finite coordinate sampler to arbitrary parent cells of
suitable size. The local modulus is chosen before the ambient cell.
Each child may require its own continuation modulus. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermSplit
open OnlineLoss OnlineCells PermCoordinates
set_option maxHeartbeats 1700000

variable {A Ω : Type} {n m : ℕ} {s : Finset Ω}

/-- Project the coordinate in a finite product. Values outside the
current cell are irrelevant, but we still return a total function. -/
def project (e : s ≃ Fin n × Fin m) (hn : 0 < n) (draw : Fin n → A) (w : Ω) : A :=
  if h : w ∈ s then draw (e ⟨w,h⟩).1 else draw ⟨0,hn⟩

theorem copies (e : s ≃ Fin n × Fin m) (hn : 0 < n) (draw : Fin n → A) (a : A) :
    (child s (project e hn draw) a).card = (child univ draw a).card * m := by
  rw [child,child,card_filter,card_filter,← sum_coe_sort]
  calc
    _ = ∑ z : Fin n × Fin m, if draw z.1 = a then (1:ℕ) else 0 := by
      apply Fintype.sum_equiv e
      intro w
      rw [project,dite_eq_left w.property]
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_mul]
      refine sum_congr rfl fun i _ => ?_
      change (∑ _ : Fin m, if draw i = a then (1:ℕ) else 0) = _
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,mul_comm]

theorem divide [Fintype A] {k : Law A} (sample : Sampled k)
    (f : A → ℕ) (hf : ∀ a, 0 < f a) :
    ∃ n : ℕ, 0 < n ∧ ∀ (Ω : Type) (s : Finset Ω), n ∣ s.card →
      ∃ u : Ω → A, splitLaw s u k ∧ ∀ a, f a ∣ (child s u a).card := by
  obtain ⟨n,hn,draw,law⟩ := sample
  refine ⟨n * ∏ a, f a,Nat.mul_pos hn (prod_pos fun a _ => hf a),?_⟩
  intro Ω s hs
  obtain ⟨b,hb⟩ := hs
  let m := (∏ a, f a) * b
  have hm : s.card = n * m := hb.trans (Nat.mul_assoc _ _ _)
  let e : s ≃ Fin n × Fin m := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hm])
  refine ⟨project e hn draw,?_,?_⟩
  · intro a
    rw [copies,Nat.cast_mul,law a,card_univ,Fintype.card_fin,hm,Nat.cast_mul n m]
    rw [mul_right_comm]
  · intro a
    rw [copies]
    have hd : f a ∣ m := dvd_mul_of_dvd_left (dvd_prod_of_mem f (mem_univ a)) _
    exact dvd_mul_of_dvd_right hd _

end CST2.PermSplit
#print axioms CST2.PermSplit.copies
#print axioms CST2.PermSplit.divide
