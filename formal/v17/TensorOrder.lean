import TensorImage

/-! Exposure order for every fixed mask as an explicit permutation
of the integer time indices. The same order defines the conditioning
cells in TensorUniform. -/
namespace CST2.TensorOrder
open Tensor TensorImage
set_option maxHeartbeats 1900000

def rank : {n : ℕ} → Word Bool n → Word Bool n → ℕ
  | 0 => fun _ _ => 0
  | n+1 => fun (s a : Bool × Word Bool n) =>
    (if a.1 = s.1 then 0 else 2^n) + rank s.2 a.2

variable {n : ℕ}

theorem bound (s a : Word Bool n) : rank s a < 2^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    obtain ⟨s,w⟩ := s
    obtain ⟨a,v⟩ := a
    have h := ih w v
    simp only [rank,pow_succ]
    split <;> omega

theorem before (s a i : Word Bool n) :
    earlier s a i ↔ rank s i < rank s a := by
  induction n with
  | zero => exact iff_of_false id (lt_irrefl _)
  | succ n ih =>
    obtain ⟨s,w⟩ := s
    obtain ⟨a,v⟩ := a
    obtain ⟨i,u⟩ := i
    have hu := bound w u
    have hv := bound w v
    cases s <;> cases a <;> cases i <;> simp [rank,earlier,ih] <;> omega

theorem unique (s : Word Bool n) : Function.Injective (rank s) := by
  induction n with
  | zero => rintro ⟨⟩ ⟨⟩ _; rfl
  | succ n ih =>
    obtain ⟨s,w⟩ := s
    rintro ⟨a,v⟩ ⟨i,u⟩ e
    have hu := bound w u
    have hv := bound w v
    have h : a = i := by
      cases s <;> cases a <;> cases i <;> simp [rank] at e ⊢ <;> omega
    subst a
    simp only [rank] at e
    exact Prod.ext rfl (ih w (Nat.add_left_cancel e))

def time (s a : Word Bool n) : Fin (2^n) := ⟨rank s a,bound s a⟩

theorem permutation (s : Word Bool n) : Function.Bijective (time s) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨fun _ _ h => unique s (congrArg Fin.val h),?_⟩
  rw [word_card,Fintype.card_bool,Fintype.card_fin]

end CST2.TensorOrder
#print axioms CST2.TensorOrder.bound
#print axioms CST2.TensorOrder.before
#print axioms CST2.TensorOrder.unique
#print axioms CST2.TensorOrder.permutation
