import PermSteps
import PadKey
import Mathlib.Data.Fintype.BigOperators

/-! B.4 with actual 168-byte XOR absorption and a 32-byte capacity.
An assignment is identified by its padded key and zero-based index.
Squeezing repeatedly adds zero blocks to that same path. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermPath
open PermLog PermSteps PadKey FramedKey

abbrev Capacity := Fin 32 → Byte
abbrev Graph := Log Block Capacity

def xorByte (a b : Byte) : Byte :=
  ⟨a.val ^^^ b.val,Nat.xor_lt_two_pow (n := 8) a.isLt b.isLt⟩

theorem xor_cancel (a b : Byte) : xorByte a (xorByte a b) = b := by
  apply Fin.ext
  change a.val ^^^ (a.val ^^^ b.val) = b.val
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

def xorRate (a : Block) : Block ≃ Block where
  toFun b i := xorByte (a i) (b i)
  invFun b i := xorByte (a i) (b i)
  left_inv _ := funext fun _ => xor_cancel _ _
  right_inv _ := funext fun _ => xor_cancel _ _

theorem rate_size : Fintype.card Block = 2^1344 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  decide +kernel

theorem capacity_size : Fintype.card Capacity = 2^256 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  decide +kernel

variable {G H J : Graph} {x y : Block × Capacity} (l : Label)

/-- At first assignment of a stream block, the earlier squeeze blocks
are present strictly before the current call, while the new path is absent. -/
theorem assignment (hg : Good xorRate G) (step : Step xorRate G x y H)
    (hx : x ∉ G.image Prod.fst) (k : Key) (j : ℕ)
    (path : Last xorRate G x (reversePath l (k,j))) :
    Trace xorRate H y (reversePath l (k,j)) ∧
    (¬∃ z, Trace xorRate G z (reversePath l (k,j))) ∧
    (∀ i < j, ∃ z, Trace xorRate G z (reversePath l (k,i))) := by
  have live : Reach xorRate G x.2 := by
    obtain ⟨a,_,p,t,_,_⟩ := path
    exact ⟨a,p,t⟩
  obtain ⟨p,hp,now,unused⟩ := fresh xorRate hg step (by
    have he (i j : DecidableEq (Block × Capacity)) :
        @Finset.image ((Block × Capacity) × (Block × Capacity)) (Block × Capacity)
          i Prod.fst G = @Finset.image _ _ j Prod.fst G := by
      rw [Subsingleton.elim i j]
    intro h
    apply hx
    exact (show ∀ i j, x ∈ @Finset.image _ _ i Prod.fst G → x ∈ @Finset.image _ _ j Prod.fst G from
      fun i j h' => by rw [← he i j]; exact h') _ _ h) live
  have eq := last_unique xorRate hg hp path
  subst p
  refine ⟨now,unused,?_⟩
  intro i hi
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨a,b,q,t,_,e⟩ := path
    change List.replicate (j+1) (0 : Block) ++ padded l k = b :: q at e
    rw [List.replicate_succ,List.cons_append] at e
    have tail := (List.cons.inj e).2
    rw [← tail] at t
    exact previous xorRate (padded l) (k := k) (Nat.le_of_lt_succ hi) ⟨_,t⟩

/-- A capacity cannot identify two different stream coordinates. -/
theorem unambiguous (hg : Good xorRate G) {z w : Block × Capacity}
    {a b : Key × ℕ} (cap : z.2 = w.2)
    (ta : Trace xorRate G z (reversePath l a)) (tb : Trace xorRate G w (reversePath l b)) :
    a = b ∧ z = w := by
  obtain ⟨e,t⟩ := hg.unique ta tb cap
  exact ⟨reversePath_inj l t,e⟩

/-- N ≤ P on each completed path. The key set may include streams
queried speculatively before their ancestors are read by the verifier. -/
theorem online_bound (history : Later xorRate ∅ G) (keys : Finset Key)
    (seen : ∀ k ∈ keys, ∃ j z, Trace xorRate G z (reversePath l (k,j))) :
    Good xorRate G ∧ 1 ≤ (F xorRate G).card ∧ (F xorRate G).card ≤ G.card + 1 ∧
      keys.card ≤ G.card := by
  have hg := maintained xorRate history (initial xorRate)
  exact ⟨hg,card_pos.mpr (nonempty ..),hg.small,
    stream_count xorRate (padded l) hg (final_nonzero l) (padded_inj l) keys seen⟩

end CST2.PermPath
#print axioms CST2.PermPath.xor_cancel
#print axioms CST2.PermPath.rate_size
#print axioms CST2.PermPath.capacity_size
#print axioms CST2.PermPath.assignment
#print axioms CST2.PermPath.unambiguous
#print axioms CST2.PermPath.online_bound
