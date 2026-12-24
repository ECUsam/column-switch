import Extraction

/-! The two full mask trees used to budget the starting states. A level is
indexed by the logarithm of its padded width, not by the height of a node.
Low index bits are the first state word in this numbering of digests. -/

open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Merkle

structure Level where
  tree : Bool
  bits : ℕ
deriving DecidableEq

def depth (compact tail : Bool) : ℕ :=
  if tail then (if compact then 15 else 14) else 17

def Level.valid (c : Bool) (l : Level) := l.bits ≤ depth c l.tree

def mask (a : Digest) (i : ℕ) : Digest :=
  ⟨(a.val ^^^ i) % 2^256, Nat.mod_lt _ (by decide +kernel)⟩

theorem mask_cancel (a : Digest) {i : ℕ} (hi : i < 2^256) :
    mask (mask a i) i = a := by
  apply Fin.ext
  simp only [mask, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt hi), Nat.xor_assoc,
    Nat.xor_self, Nat.xor_zero, Nat.mod_eq_of_lt a.isLt]

theorem mask_inj {a : Digest} {i j : ℕ} (hi : i < 2^256) (hj : j < 2^256)
    (h : mask a i = mask a j) : i = j := by
  have eq := congrArg Fin.val h
  simp only [mask, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt hi),
    Nat.mod_eq_of_lt (Nat.xor_lt_two_pow a.isLt hj)] at eq
  have ha := congrArg (fun u => a.val ^^^ u) eq
  simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using ha

def coset (a : Digest) (e : ℕ) := (range (2^e)).image (mask a)

theorem coset_mem {a d : Digest} {i e : ℕ}
    (hi : i < 2^e) (eq : mask a i = d) : d ∈ coset a e :=
  mem_image.mpr ⟨i, mem_range.mpr hi, eq⟩

theorem depth_le (c b : Bool) : depth c b ≤ 256 := by cases c <;> cases b <;> decide

theorem nested {a b : Digest} {i j e : ℕ} (he : e ≤ 256)
    (hi : i < 2^e) (hj : j < 2^e) (h : mask a i = mask b j) :
    a ∈ coset b e := by
  have he' := Nat.pow_le_pow_right (by decide : 0 < 2) he
  have hj' := lt_of_lt_of_le hj he'
  apply coset_mem (Nat.xor_lt_two_pow hj hi)
  have step : mask b (j ^^^ i) = mask (mask b j) i := by
    simp only [mask, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow b.isLt hj'), Nat.xor_assoc]
  rw [step, ← h, mask_cancel a (lt_of_lt_of_le hi he')]

def stack (f : ℕ → Digest) (n : ℕ) : Finset Digest :=
  (range (n+1)).biUnion (fun k => coset (f k) k)

theorem stack_card (f : ℕ → Digest) (n : ℕ) : (stack f n).card + 1 ≤ 2^(n+1) := by
  have c (k : ℕ) : (coset (f k) k).card ≤ 2^k := card_image_le.trans_eq (card_range _)
  induction n with
  | zero =>
    simpa only [stack, range_one, singleton_biUnion, pow_zero, zero_add, pow_one] using
      Nat.add_le_add_right (c 0) 1
  | succ n ih =>
    have step : stack f (n+1) = coset (f (n+1)) (n+1) ∪ stack f n := by
      unfold stack
      rw [range_add_one, biUnion_insert]
    rw [step, pow_succ _ (n+1)]
    have h := (card_union_le _ _).trans (Nat.add_le_add_right (c (n+1)) (stack f n).card)
    omega

def unionStarts (c : Bool) (iv : Digest) (f : Level → Digest) :=
  insert iv (stack (fun k => f ⟨false,k⟩) (depth c false) ∪
    stack (fun k => f ⟨true,k⟩) (depth c true))

theorem union_card (c : Bool) (iv : Digest) (f : Level → Digest) :
    ((unionStarts c iv f).card : ℚ) ≤ Compose.bases c := by
  unfold Compose.bases
  apply Nat.cast_le.mpr
  have h := stack_card (fun k => f ⟨false,k⟩) (depth c false)
  have g := stack_card (fun k => f ⟨true,k⟩) (depth c true)
  apply (card_insert_le _ _).trans
  refine (Nat.add_le_add_right (card_union_le _ _) 1).trans ?_
  have e : 2^(depth c false + 1) = 2*131072 := rfl
  have e' : 2^(depth c true + 1) = 2*Numeric.points c := by cases c <;> decide
  omega

theorem in_union {c : Bool} {iv d : Digest} {f : Level → Digest} {l : Level}
    (hv : l.valid c) (h : d ∈ coset (f l) l.bits) : d ∈ unionStarts c iv f := by
  have aux : d ∈ stack (fun k => f ⟨l.tree,k⟩) (depth c l.tree) :=
    mem_biUnion.mpr ⟨l.bits, mem_range.mpr (Nat.lt_succ_of_le hv), h⟩
  apply mem_insert_of_mem
  cases l with
  | mk b n =>
    cases b
    · exact mem_union_left _ aux
    · exact mem_union_right _ aux

def Conflict (c : Bool) (iv : Digest) (f : Level → Digest) (l : Level) (a : Digest) : Prop :=
  l.valid c ∧ ((∃ i < 2^l.bits, mask a i = iv) ∨
    ∃ e : Level, e.valid c ∧ e ≠ l ∧ l.bits ≤ e.bits ∧
      ∃ i < 2^l.bits, ∃ j < 2^e.bits, mask a i = mask (f e) j)

theorem conflict_mem {c : Bool} {iv : Digest} {f : Level → Digest} {l : Level} {a : Digest}
    (h : Conflict c iv f l a) :
    a ∈ unionStarts c iv (fun k => if k = l then iv else f k) := by
  obtain ⟨hl, h⟩ := h
  rcases h with ⟨i,hi,hit⟩ | ⟨e,he,ne,hb,i,hi,j,hj,hit⟩
  · apply in_union hl
    rw [ite_eq_left rfl]
    exact coset_mem hi (hit ▸ mask_cancel a (lt_of_lt_of_le hi
      (Nat.pow_le_pow_right (by decide) (Nat.le_trans hl (depth_le _ _)))))
  · apply in_union he
    rw [ite_eq_right ne]
    exact nested (Nat.le_trans he (depth_le _ _))
      (lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) hb)) hj hit

end RationalSwitch.Merkle
