import StreamUnion

/-! Appendix B.5. Group the concrete setup exceptions from C through
G by their exponents. They may be dependent. Each individual probability
estimate and its implication for the generated code are separate inputs. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.SetupUnion
open Filtration WorkNumbers ProductAverage
set_option maxHeartbeats 1400000

def exponents (r : Profile) : ℕ × ℕ × ℕ × ℕ :=
  if !r.packed then (10,147,24,160)
  else if r.head.T = 92714 then (0,165,24,160)
  else if r.head.T = 98424 then (1,165,24,160)
  else if r.head.T = 35714 then (3,165,0,160)
  else (3,164,0,160)

def count₁ (r : Profile) := (exponents r).1
def count₂ (r : Profile) := (exponents r).2.2.1
def rate₁ (r : Profile) : ℚ := 1/2^(exponents r).2.1
def rate₂ (r : Profile) : ℚ := 1/2^(exponents r).2.2.2

theorem prices {r : Profile} (hr : r ∈ profiles) :
    (count₁ r : ℚ)*rate₁ r + (count₂ r : ℚ)*rate₂ r = r.setup := by
  have h : profiles.all (fun p => decide
    ((count₁ p : ℚ)*rate₁ p + (count₂ p : ℚ)*rate₂ p = p.setup)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {r : Profile}

structure Events (Ω : Type) [Fintype Ω] (r : Profile) where
  first : Fin (count₁ r) → Ω → Prop
  second : Fin (count₂ r) → Ω → Prop
  hf : ∀ i, prob (first i) ≤ rate₁ r
  hs : ∀ i, prob (second i) ≤ rate₂ r

def bad (e : Events Ω r) (w : Ω) := (∃ i, e.first i w) ∨ ∃ j, e.second j w

theorem group {n : ℕ} {p : ℚ} (f : Fin n → Ω → Prop) (h : ∀ i, prob (f i) ≤ p) :
    prob (fun w => ∃ i, f i w) ≤ n*p := by
  let x := Classical.arbitrary Ω
  rw [StreamUnion.prob_eq _ x]
  have g : avg ⊤ (ind fun w => ∃ i, f i w) x ≤
      avg ⊤ (fun w => ∑ i, ind (f i) w) x := by
    apply avg_mono
    intro w _
    apply GateCharge.indicator_union univ f
    rintro ⟨i,hi⟩
    exact ⟨i,mem_univ _,hi⟩
  refine g.trans ?_
  rw [GateCharge.avg_sum]
  have each (i : Fin n) : avg ⊤ (ind (f i)) x ≤ p :=
    (StreamUnion.prob_eq (f i) x).symm.trans_le (h i)
  refine (sum_le_sum (fun i _ => each i)).trans ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem once (e : Events Ω r) (hr : r ∈ profiles) : prob (bad e) ≤ r.setup := by
  let x := Classical.arbitrary Ω
  refine (StreamUnion.cover_three (bad e) (fun w => ∃ i, e.first i w)
      (fun w => ∃ i, e.second i w) (fun _ => False) x
      (fun _ h => h.imp_right Or.inl)).trans ?_
  have z : prob (fun _ : Ω => False) = 0 := by simp [prob]
  rw [z,add_zero,← prices hr]
  exact add_le_add (group e.first e.hf) (group e.second e.hs)

end CST2.SetupUnion
#print axioms CST2.SetupUnion.prices
#print axioms CST2.SetupUnion.group
#print axioms CST2.SetupUnion.once
