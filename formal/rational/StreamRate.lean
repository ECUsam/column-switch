import StreamSplit
import ClockBankWire

/-! A first rate block, n further independent rate blocks, and a private
completion coordinate. All 42 little-endian words of every block are
retained. The permutation/stream coupling is separate from this lemma. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Stream
open Clock.Bank Prefix
set_option exponentiation.threshold 2048
set_option maxRecDepth 5500
set_option maxHeartbeats 1400000

abbrev Limb := Fin (2^32)

def digits : (n : ℕ) → Fin ((2^32)^n) ≃ (Fin n → Limb)
  | 0 => ⟨fun _ i => Fin.elim0 i, fun _ => ⟨0,by decide⟩,
      fun i => Fin.ext (by have := i.isLt; simp at this; omega),
      fun _ => funext (fun i => Fin.elim0 i)⟩
  | n + 1 =>
    ((((finCongr (pow_succ (2^32 : ℕ) n)).trans finProdFinEquiv.symm).trans
       (Equiv.prodComm _ _)).trans (Equiv.prodCongr (Equiv.refl _) (digits n))).trans
       (Fin.consEquiv (fun _ => Limb))

theorem digits_first {n : ℕ} (x : Fin ((2^32)^(n+1))) :
    (digits (n+1) x 0).val = x.val % 2^32 := by
  rw [digits]
  rfl

theorem digits_tail {n : ℕ} (x : Fin ((2^32)^(n+1))) (j : Fin n) :
    digits (n+1) x j.succ =
      digits n (finProdFinEquiv.symm (finCongr (pow_succ (2^32 : ℕ) n) x)).1 j := by
  rw [digits]
  rfl

def words : Rate ≃ (Fin 42 → Limb) :=
  (finCongr (show 2^1344 = (2^32 : ℕ)^42 by decide +kernel)).trans (digits 42)

abbrev Aux (n : ℕ) (A : Type) := (Fin n → Rate) × A
abbrev Answer (n : ℕ) (A : Type) := Digest × Aux n A × High
abbrev Residue (n : ℕ) := Fin ((n+1)*42) → Limb

def blocks (n : ℕ) (A : Type) : Answer n A ≃ (Fin (n+1) → Rate) × A where
  toFun w := (Fin.cons (ratePair.symm (w.1,w.2.2)) w.2.1.1,w.2.1.2)
  invFun v := ((ratePair (v.1 0)).1,((fun j => v.1 j.succ),v.2),(ratePair (v.1 0)).2)
  left_inv w := by simp
  right_inv v := by
    simp only [Prod.mk.eta,Equiv.symm_apply_apply]
    refine Prod.ext ?_ rfl
    funext i
    cases i using Fin.cases <;> simp

def flatten (n : ℕ) : (Fin (n+1) → Rate) ≃ Residue n :=
  ((Equiv.arrowCongr (Equiv.refl _) words).trans (Equiv.curry _ _ _).symm).trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _))

theorem flatten_order {n : ℕ} (v : Fin (n+1) → Rate) (i : Fin (n+1)) (j : Fin 42) :
    flatten n v (finProdFinEquiv (i,j)) = words (v i) j := by
  change words (v (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)
    (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2 = _
  rw [Equiv.symm_apply_apply]

def tape (n : ℕ) (A : Type) : Answer n A ≃ Residue n × A :=
  (blocks n A).trans (Equiv.prodCongr (flatten n) (Equiv.refl _))

variable {A : Type} {n : ℕ}

/-- A concrete request view. Its inverse overwrites the accepted words
with the independent completion coordinate, keeping all other data. -/
def view (n : ℕ) (p : Parser Limb A) : Answer n A ≃ A × Residue n :=
  (tape n A).trans (p.split _)

theorem read_view (p : Parser Limb A) (w : Answer n A)
    {a : A} {xs ys zs : List Limb} (h : p.read xs = some (a,ys))
    (pre : List.ofFn (tape n A w).1 = xs ++ zs) :
    (view n p w).1 = a :=
  p.split_prefix h pre (tape n A w).2

/-- The first 42 words depend on the rate supplied by the bank. The
remaining words come from its independent auxiliary coordinate. -/
theorem bank_blocks {U : Type} (aux : Journal.Wire.Address U → Type)
    (i : Journal.Wire.Address U) (key : (Journal.Wire.decode i).isKey)
    (iso : aux i ≃ Aux n A) (s : Public aux i) (r : Rate) :
    let v := reply aux i s r
    (blocks n A (v.1,iso v.2.1,v.2.2)).1 = Fin.cons r (iso s.2.1).1 := by
  simp [reply,key,blocks]

end RationalSwitch.Stream