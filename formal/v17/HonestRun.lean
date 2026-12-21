import Tensor
import Packing
import HonestBatch
import LocalFold

/-! Section 5.1. Algebraic completeness for arbitrary finite schedules.
A batch can have no samples, or repeat positions. An ordinary fold has
zero correction. Each packet is the algebraic view after honest parsing
and authenticated contraction. The last comparison is evaluated from the
initial weight and suffix evaluations of every added weight term. -/
open Polynomial Finset
noncomputable section
namespace CST2.HonestRun
open HonestBatch Tensor
set_option maxHeartbeats 1000000

abbrev Vec (E : Type) (n : ℕ) := Word Bool n → E

variable {E : Type} [Field E] {n : ℕ}

def side (x : Vec E (n+1)) (b : Bool) : Vec E n := fun i => x (b,i)

def fold (t : E) (x : Vec E (n+1)) : Vec E n :=
  (1-t) • side x false + t • side x true

def lin (w : Vec E n) : Vec E n →ₗ[E] E where
  toFun x := dot w x
  map_add' x y := by simp [dot, mul_add, sum_add_distrib]
  map_smul' a x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl (fun _ _ => mul_left_comm ..)

theorem lin_add (u w : Vec E n) : lin (u + w) = lin u + lin w := by
  ext x
  simp [lin, dot, add_mul, sum_add_distrib]

theorem lin_smul (t : E) (w : Vec E n) : lin (t • w) = t • lin w := by
  ext x
  simp [lin, dot, mul_sum, mul_assoc]

theorem lin_zero : lin (0 : Vec E n) = 0 := by
  ext x
  simp [lin, dot]

theorem dot_halves (x w : Vec E (n+1)) :
    dot w x = lin (side w false) (side x false) + lin (side w true) (side x true) := by
  change (∑ i : Bool × Word Bool n, w i * x i) = _
  rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
  rfl

theorem value_add (x y : Vec E n) (t : Word E n) :
    value n (x+y) t = value n x t + value n y t := by
  simp [value, mul_add, sum_add_distrib]

theorem value_fold (x : Vec E (n+1)) (u : E) (t : Word E n) :
    value n (fold u x) t = value (n+1) x (u,t) := by
  rw [Tensor.value_step, fold, value_add, add_comm]
  simp only [value, side, Pi.smul_apply, smul_eq_mul, mul_sum, mul_left_comm]

theorem value_last (x : Vec E 0) : value 0 x () = x () := by
  change (∑ i : Unit, chi 0 () i * x i) = x ()
  rw [show (univ : Finset Unit) = {()} by decide, sum_singleton]
  simp [chi]

/-- The sample alphabet and the number of draws may vary by round. -/
structure Round (E : Type) (n : ℕ) where
  cols : ℕ
  draws : ℕ
  D : Fin cols → Vec E (n+1)
  idx : Fin draws → Fin cols
  η : Fin draws → E
  quartic : Bool
  h₀ : Vec E n
  h₁ : Vec E n
  t : E

def delta (a : Round E n) : Vec E (n+1) :=
  fun i => ∑ r, a.η r * a.D (a.idx r) i

def batch (a : Round E n) (x : Vec E (n+1)) : E :=
  dot a.η (fun r => dot (a.D (a.idx r)) x)

theorem batch_ok (a : Round E n) (x w : Vec E (n+1)) (ν : E)
    (h : dot w x = ν) : dot (w + delta a) x = ν + batch a x :=
  HonestBatch.update a.D a.idx a.η x w ν _ h (fun _ => rfl)

def active (a : Round E n) (h : Vec E n) : Vec E n := if a.quartic then h else 0

def correction (a : Round E n) : Vec E n :=
  (a.t*(1-a.t)) • (active a a.h₀ + a.t • active a a.h₁)

def after (a : Round E n) (w : Vec E (n+1)) : Vec E n :=
  fold a.t (w + delta a) + correction a

def poly (a : Round E n) (x w : Vec E (n+1)) : E[X] :=
  LocalFold.reply (lin (side w false)) (lin (side w true))
    (lin (active a a.h₀)) (lin (active a a.h₁)) (side x false) (side x true)

theorem early (a : Round E n) (x w : Vec E (n+1)) :
    (poly a x (w + delta a)).coeff 3 = (poly a x w).coeff 3 := by
  simp only [poly, LocalFold.reply_cubic]

theorem endpoints (a : Round E n) (x w : Vec E (n+1)) :
    (poly a x w).eval 0 + (poly a x w).eval 1 = dot w x := by
  rw [poly, LocalFold.reply_endpoints, dot_halves x w]

theorem degree (a : Round E n) (x w : Vec E (n+1)) :
    (poly a x w).natDegree ≤ if a.quartic then 4 else 2 := by
  cases h : a.quartic
  · simp only [poly, active, h, Bool.false_eq_true, ite_false, lin_zero]
    exact LocalFold.plain_degree ..
  · exact LocalFold.reply_degree ..

theorem next_dot (a : Round E n) (x w : Vec E (n+1)) :
    dot (after a w) (fold a.t x) = (poly a x (w + delta a)).eval a.t := by
  change lin (after a w) (fold a.t x) = _
  simp only [after, fold, correction, lin_smul, lin_add, poly, LocalFold.reply_eval]


/-- The omitted linear coefficient is recovered from the endpoint sum.
At degree two the last two summands vanish automatically. -/
def linearTerm (g : E[X]) (ν : E) : E :=
  ν - 2 * g.coeff 0 - (g.coeff 2 + g.coeff 3 + g.coeff 4)

theorem decode_linear (a : Round E n) (x w : Vec E (n+1)) :
    (poly a x w).coeff 1 = linearTerm (poly a x w) (dot w x) := by
  rw [dot_halves x w]
  simp only [linearTerm, poly, LocalFold.expansion, coeff_add, coeff_C_mul_X_pow,
    coeff_C_mul_X, coeff_C]
  norm_num
  ring

inductive Plan (E : Type) : ℕ → Type where
  | done : Plan E 0
  | step {n : ℕ} (a : Round E n) (tail : Plan E n) : Plan E (n+1)

/-- A parsed algebraic packet. The increment is computed from
authenticated values. The early coefficient is fixed before the batch. -/
structure Packet (E : Type) [Field E] where
  quartic : Bool
  inc : E
  early : E
  g : E[X]
  challenge : E

def packet (a : Round E n) (x w : Vec E (n+1)) : Packet E :=
  ⟨a.quartic, batch a x, (poly a x w).coeff 3, poly a x (w + delta a), a.t⟩

def checks : List (Packet E) → E → E → Prop
  | [], ν, goal => ν = goal
  | f::fs, ν, goal =>
    f.g.natDegree ≤ (if f.quartic then 4 else 2) ∧
    f.g.eval 0 + f.g.eval 1 = ν + f.inc ∧
    f.g.coeff 1 = linearTerm f.g (ν + f.inc) ∧
    (f.quartic = true → f.g.coeff 3 = f.early) ∧
    checks fs (f.g.eval f.challenge) goal

def point : {n : ℕ} → Plan E n → Word E n
  | _, .done => ()
  | _, .step a p => (a.t, point p)

def frames : {n : ℕ} → Plan E n → Vec E n → Vec E n → List (Packet E)
  | _, .done, _, _ => []
  | _, .step a p, x, w =>
    packet a x w :: frames p (fold a.t x) (after a w)

/-- Each batch enters immediately before its fold. Each direction
correction enters immediately afterwards, using the shorter suffix. -/
def extra : {n : ℕ} → Plan E n → E
  | _, .done => 0
  | n+1, .step a p =>
    value (n+1) (delta a) (a.t, point p) + value n (correction a) (point p) + extra p

theorem terminal_weight (a : Round E n) (p : Plan E n) (w : Vec E (n+1)) :
    value n (after a w) (point p) + extra p =
    value (n+1) w (point (.step a p)) + extra (.step a p) := by
  rw [after, value_add, value_fold, value_add w (delta a) (a.t, point p), point, extra]
  ring

theorem step_ok (a : Round E n) (x w : Vec E (n+1)) (ν goal : E)
    (h : dot w x = ν) (tail : List (Packet E))
    (ht : checks tail (dot (after a w) (fold a.t x)) goal) :
    checks (packet a x w :: tail) ν goal := by
  have hb := batch_ok a x w ν h
  rw [next_dot] at ht
  simp only [checks, packet]
  exact ⟨degree .., (endpoints ..).trans hb, by rw [← hb, decode_linear],
    fun _ => early .., ht⟩

/-- Honest algebraic verification, for any dimensions, indices and draws. -/
theorem complete (p : Plan E n) (x w : Vec E n) (ν : E) (h : dot w x = ν) :
    checks (frames p x w) ν
      (value n x (point p) * (value n w (point p) + extra p)) := by
  induction p generalizing ν with
  | done =>
    rw [frames, checks, extra, point, value_last, value_last, add_zero, ← h]
    change (∑ i : Unit, w i * x i) = _
    rw [show (univ : Finset Unit) = {()} by decide, sum_singleton, mul_comm]
  | @step n a p ih =>
    rw [frames]
    apply step_ok _ _ _ _ _ h
    rw [← terminal_weight, point, ← value_fold]
    exact ih _ _ _ rfl


/-- At a chosen boundary s (3*d for d switches), disclose the whole
remaining message. Its verifier evaluation uses only the suffix draws. -/
def disclose : {n : ℕ} → Plan E n → ℕ → Vec E n →
    Σ k, Vec E k × Word E k
  | _, .done, _, x => ⟨0, x, ()⟩
  | n+1, .step a p, 0, x => ⟨n+1, x, (a.t, point p)⟩
  | _, .step a p, s+1, x => disclose p s (fold a.t x)

def disclosedValue (v : Σ k, Vec E k × Word E k) : E := value v.1 v.2.1 v.2.2

theorem remaining (p : Plan E n) (x : Vec E n) (s : ℕ) :
    (disclose p s x).1 = n-s := by
  induction p generalizing s with
  | done => rw [disclose, Nat.zero_sub]
  | @step n a p ih =>
    cases s with
    | zero => rfl
    | succ s => rw [disclose, ih, Nat.succ_sub_succ_eq_sub]

theorem disclosure (p : Plan E n) (x : Vec E n) (s : ℕ) :
    disclosedValue (disclose p s x) = value n x (point p) := by
  induction p generalizing s with
  | done => rfl
  | @step n a p ih =>
    cases s with
    | zero => rfl
    | succ s => rw [disclose, ih, point, value_fold]

theorem batch_rows (a : Round E n) (t : Word E (n+1)) :
    value (n+1) (delta a) t =
      ∑ r, a.η r * value (n+1) (a.D (a.idx r)) t := by
  simp only [value, delta, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro i _
  ring

variable {b : ℕ}

/-- The input is regarded in the challenge field by extension of scalars. -/
def project (X : Fin (b+1) → Vec E n) (π : Fin (b+1) → E) : Vec E n :=
  fun i => ∑ j, π j * X j i

def decoded (X : Fin (b+1) → Vec E n) (f : Vec E n) (w : Fin (b+1) → E) :
    Fin (b+1) → E := Packing.decode w (Packing.encode w (fun j => dot f (X j)))

theorem initial (X : Fin (b+1) → Vec E n) (f h : Vec E n)
    (u γ π : Fin (b+1) → E) (β : E)
    (hu : ∑ j, u j = 1) (hγ : ∑ j, γ j = 1) :
    dot (f + β • h) (project X π) = dot π (decoded X f u + β • decoded X h γ) := by
  unfold decoded
  rw [Packing.decode_encode _ _ hu, Packing.decode_encode _ _ hγ]
  have hD := HonestBatch.contract_encode (fun _ : Unit => f + β • h) X π ()
  refine hD.trans ?_
  unfold dot
  apply sum_congr rfl
  intro j _
  simp [add_mul, sum_add_distrib, mul_assoc, mul_sum]

/-- Projection and difference decoding through the final equality.
The old-column values are produced from the honest contraction, the
arithmetic portion of authentication. No condition on draws is needed. -/
theorem completeness (p : Plan E n) (d : ℕ) (hd : 3*d ≤ n)
    (X : Fin (b+1) → Vec E n) (f h : Vec E n)
    (u γ π : Fin (b+1) → E) (β : E)
    (hu : ∑ j, u j = 1) (hγ : ∑ j, γ j = 1) :
    let x := project X π
    let w := f + β • h
    let ν := dot π (decoded X f u + β • decoded X h γ)
    let terminal := disclose p (3*d) x
    terminal.1 + 3*d = n ∧
    checks (frames p x w) ν
      (disclosedValue terminal * (value n w (point p) + extra p)) := by
  dsimp only
  rw [remaining, Nat.sub_add_cancel hd, disclosure]
  exact ⟨rfl, complete p _ _ _ (initial X f h u γ π β hu hγ)⟩

end CST2.HonestRun
#print axioms CST2.HonestRun.lin_add
#print axioms CST2.HonestRun.lin_smul
#print axioms CST2.HonestRun.lin_zero
#print axioms CST2.HonestRun.dot_halves
#print axioms CST2.HonestRun.value_add
#print axioms CST2.HonestRun.value_fold
#print axioms CST2.HonestRun.value_last
#print axioms CST2.HonestRun.batch_ok
#print axioms CST2.HonestRun.early
#print axioms CST2.HonestRun.endpoints
#print axioms CST2.HonestRun.degree
#print axioms CST2.HonestRun.next_dot
#print axioms CST2.HonestRun.decode_linear
#print axioms CST2.HonestRun.terminal_weight
#print axioms CST2.HonestRun.step_ok
#print axioms CST2.HonestRun.complete
#print axioms CST2.HonestRun.remaining
#print axioms CST2.HonestRun.disclosure
#print axioms CST2.HonestRun.batch_rows
#print axioms CST2.HonestRun.initial
#print axioms CST2.HonestRun.completeness
