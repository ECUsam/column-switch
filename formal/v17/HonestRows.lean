import HonestRun

/-! Honest authentication arithmetic for a switch and the head.
The key identity is for every block of high bits simultaneously.
At three bits an eight-component encoded column contracts to the
encoding of the message after three successive ordinary message folds.
-/
noncomputable section
namespace CST2.HonestRows
open Tensor HonestBatch HonestRun
set_option maxHeartbeats 1400000

variable {E : Type} [Field E] {b m n : ℕ}

/-- Normalize high-bit-first tensor weights at arbitrary field points. -/
theorem normalize (t : Word E m) : (∑ j, chi m t j) = 1 := by
  suffices h : value m (fun _ => (1:E)) t = 1 by
    simpa only [value, mul_one] using h
  induction m with
  | zero =>
    have he : t = () := Subsingleton.elim (α := Unit) _ _
    rw [he, value_last]
  | succ m ih =>
    change E × Word E m at t
    obtain ⟨u,t⟩ := t
    rw [value_step, ih]
    ring

def weights (e : Fin (b+1) ≃ Word Bool m) (t : Word E m) : Fin (b+1) → E :=
  fun j => chi m t (e j)

theorem weights_sum (e : Fin (b+1) ≃ Word Bool m) (t : Word E m) :
    (∑ j, weights e t j) = 1 := (e.sum_comp (chi m t)).trans (normalize t)

/-- The actual projected sample can use encoded head columns directly. -/
theorem head_column (X : Fin (b+1) → Vec E n) (π : Fin (b+1) → E) (D : Vec E n) :
    dot D (project X π) = dot π (fun j => dot D (X j)) :=
  contract_encode (fun _ : Unit => D) X π ()

/-- Split the leading m bits, retaining n bits per row. -/
def row : (m n : ℕ) → Vec E (n+m) → Word Bool m → Vec E n
  | 0, _, x, _ => x
  | m+1, n, x, i =>
    let j : Bool × Word Bool m := i
    row m n (side x j.1) j.2

/-- Contract the same high bits successively in transmission order. -/
def contract : (m n : ℕ) → Vec E (n+m) → Word E m → Vec E n
  | 0, _, x, _ => x
  | m+1, n, x, t =>
    let z : E × Word E m := t
    contract m n (fold z.1 x) z.2

theorem row_linear (x y : Vec E (n+m)) (a b : E) (i : Word Bool m) :
    row m n (a • x + b • y) i = a • row m n x i + b • row m n y i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Bool × Word Bool m at i
    obtain ⟨u,i⟩ := i
    exact ih (side x u) (side y u) i

theorem contraction (x : Vec E (n+m)) (t : Word E m) (D : Vec E n) :
    dot D (contract m n x t) = value m (fun i => dot D (row m n x i)) t := by
  induction m with
  | zero =>
    have he : t = () := Subsingleton.elim (α := Unit) _ _
    rw [he, value_last]
    rfl
  | succ m ih =>
    change E × Word E m at t
    obtain ⟨u,t⟩ := t
    change dot D (contract m n (fold u x) t) = _
    rw [ih, value_step]
    change value m (fun i => lin D (row m n (fold u x) i)) t =
      u * value m (fun i => lin D (row m n (side x true) i)) t +
      (1-u) * value m (fun i => lin D (row m n (side x false) i)) t
    simp only [value, fold, row_linear, map_add, map_smul, smul_eq_mul,
      Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring

/-- Per-column identity for the actual three-fold switch, for any
generator row, including a row sampled repeatedly. -/
theorem eight (x : Vec E (n+3)) (u v w : E) (D : Vec E n) :
    dot D (fold w (fold v (fold u x))) =
      value 3 (fun i => dot D (row 3 n x i)) (u,v,w,()) :=
  contraction (m := 3) x (u,v,w,()) D

/-- Directly substitute tensor weights at the head. The two high-bit
points need not coincide, nor must any coefficient be nonzero. -/
theorem tensor_complete (p : Plan E n) (d : ℕ) (hd : 3*d ≤ n)
    (X : Fin (b+1) → Vec E n) (e : Fin (b+1) ≃ Word Bool m)
    (u γ : Word E m) (f h : Word E n) (π : Fin (b+1) → E) (β : E) :
    let x := project X π
    let w := chi n f + β • chi n h
    let ν := dot π (decoded X (chi n f) (weights e u) + β • decoded X (chi n h) (weights e γ))
    let terminal := disclose p (3*d) x
    terminal.1 + 3*d = n ∧
    checks (frames p x w) ν
      (disclosedValue terminal * (value n w (point p) + extra p)) :=
  completeness p d hd X _ _ _ _ π β (weights_sum e u) (weights_sum e γ)


/-- A sampled scalar can be computed directly from the committed rows.
The formula indexes every draw separately. -/
theorem sampled (a : Round E n) (x : Vec E (n+1+m)) (t : Word E m) :
    batch a (contract m (n+1) x t) =
      dot a.η (fun r => value m
        (fun i => dot (a.D (a.idx r)) (row m (n+1) x i)) t) := by
  unfold batch
  apply congrArg (dot a.η)
  funext r
  exact contraction x t _

/-- Recover a packed eight-entry leaf from the seven transmitted
differences and the generator evaluation at the disclosed message. -/
theorem terminal_leaf (x : Vec E (n+3)) (t : Word E 3)
    (D : Vec E n) (e : Fin (7+1) ≃ Word Bool 3) :
    let v := fun j => dot D (row 3 n x (e j))
    Packing.decode (weights e t)
      (dot D (contract 3 n x t), fun j : Fin 7 => v j.succ - v 0) = v := by
  let v := fun j => dot D (row 3 n x (e j))
  have he : dot D (contract 3 n x t) = ∑ j, weights e t j * v j := by
    rw [contraction]
    exact (e.sum_comp (fun i => chi 3 t i * dot D (row 3 n x i))).symm
  dsimp only
  rw [he]
  exact Packing.decode_encode (weights e t) v (weights_sum e t)

end CST2.HonestRows
#print axioms CST2.HonestRows.normalize
#print axioms CST2.HonestRows.weights_sum
#print axioms CST2.HonestRows.head_column
#print axioms CST2.HonestRows.row_linear
#print axioms CST2.HonestRows.contraction
#print axioms CST2.HonestRows.eight
#print axioms CST2.HonestRows.tensor_complete
#print axioms CST2.HonestRows.sampled
#print axioms CST2.HonestRows.terminal_leaf
