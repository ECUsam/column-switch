import GateReceipt
import FreshLedger

/-! First occurrences of typed receipts on the ordered independent tape.
Repeated accesses do not create additional slots. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.GatePath
open GateReceipt GateOrder FreshOrder
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {J P S : Type} [DecidableEq J] {Y : J → Type} {t : ℕ}

/-- The inverse laws are parsing rules on the three distinct input domains.
The work digest splits into its low nonce-sized word and remaining high bits. -/
structure Codec (P : Type) (Y : J → Type) where
  decode : J → Kind P
  gate : P → J
  work : Digest → Nonce → J
  post : P → Receipt → J
  gate_iff : ∀ k a, decode k = .gate a ↔ k = gate a
  work_iff : ∀ k c u, decode k = .work c u ↔ k = work c u
  post_iff : ∀ k a r, decode k = .post a r ↔ k = post a r
  rest : P → ℕ
  pos : ∀ a, 0 < rest a
  challenge : ∀ a, Y (gate a) ≃ Digest × Fin (rest a)
  digest : ∀ c u, Y (work c u) ≃ Digest × Fin 1
  parts : Digest ≃ Nonce × Fin (2^192)
  little : ∀ d, (parts d).1 = low d
  rate : P → ℚ × ℕ

variable (M : Machine Y S) (s : S) (x : ∀ j, Y j)

def fresh (n : ℕ) (k : J) : Prop :=
  M.pick (state M x n s) = some k ∧ k ∉ keys M x n s

theorem seen (n : ℕ) (k : J) :
    k ∈ keys M x (n+1) s ↔ k ∈ keys M x n s ∨ fresh M s x n k := by
  unfold fresh
  induction n generalizing s with
  | zero =>
    cases h : M.pick s with
    | none => simp [state,keys,h]
    | some j => simp [state,keys,h,eq_comm]
  | succ n ih =>
    cases h : M.pick s with
    | none => simp [state,keys,h]
    | some j =>
      by_cases he : k = j
      · simp [state,keys,h,he]
      · simp only [keys,state,h,mem_insert,he,false_or]
        exact ih _

theorem occurs (n : ℕ) (k : J) :
    k ∈ keys M x n s ↔ ∃ m, m < n ∧ fresh M s x m k := by
  induction n with
  | zero => simp [keys]
  | succ n ih =>
    rw [seen,ih]
    constructor
    · rintro (⟨m,hm,h⟩|h)
      · exact ⟨m,by omega,h⟩
      · exact ⟨n,by omega,h⟩
    · rintro ⟨m,hm,h⟩
      by_cases he : m = n
      · exact Or.inr (he ▸ h)
      · exact Or.inl ⟨m,by omega,h⟩

theorem unique {n m : ℕ} {k : J} (hn : fresh M s x n k) (hm : fresh M s x m k) :
    n = m := by
  rcases lt_trichotomy n m with h|h|h
  · exact (hm.2 ((occurs M s x m k).mpr ⟨n,h,hn⟩)).elim
  · exact h
  · exact (hn.2 ((occurs M s x n k).mpr ⟨m,h,hm⟩)).elim

variable (D : Codec P Y)

def slot (n : ℕ) : Kind P :=
  if h : ∃ k, fresh M s x n k then D.decode (Classical.choose h) else .idle

theorem current {n : ℕ} {k : J} (hk : fresh M s x n k) :
    slot M s x D n = D.decode k := by
  have h : ∃ k, fresh M s x n k := ⟨k,hk⟩
  rw [slot,dite_eq_left h]
  exact congrArg D.decode (Option.some.inj ((Classical.choose_spec h).1.symm.trans hk.1))

theorem identify {n : ℕ} {k : J} {a : Kind P} (ha : a ≠ .idle)
    (he : ∀ q, D.decode q = a ↔ q = k) :
    slot M s x D n = a ↔ fresh M s x n k := by
  constructor
  · unfold slot
    split
    · rename_i h
      intro hh
      exact (he _ |>.mp hh) ▸ Classical.choose_spec h
    · exact fun h => (ha h.symm).elim
  · exact fun h => (current M s x D h).trans ((he k).mpr rfl)

theorem at_gate (n : ℕ) (a : P) :
    slot M s x D n = .gate a ↔ fresh M s x n (D.gate a) :=
  identify M s x D (by simp) (fun q => D.gate_iff q a)

theorem at_work (n : ℕ) (c : Digest) (u : Nonce) :
    slot M s x D n = .work c u ↔ fresh M s x n (D.work c u) :=
  identify M s x D (by simp) (fun q => D.work_iff q c u)

theorem at_post (n : ℕ) (a : P) (r : Receipt) :
    slot M s x D n = .post a r ↔ fresh M s x n (D.post a r) :=
  identify M s x D (by simp) (fun q => D.post_iff q a r)

theorem same {n : ℕ} {y : ∀ j, Y j} (h : (history M n s).r x y) :
    slot M s x D n = slot M s y D n := by
  have a : keys M x n s = keys M y n s := congrArg Prod.fst h
  have b : state M x n s = state M y n s := congrArg Prod.snd h
  have e : fresh M s x n = fresh M s y n := by
    funext k
    unfold fresh
    rw [a,b]
  unfold slot
  rw [e]

def book (t : ℕ) : Book P t where
  atKey := fun i => slot M s x D i.val
  challenge := fun a => (D.challenge a (x (D.gate a))).1
  digest := fun c u => (D.digest c u (x (D.work c u))).1
  rate := D.rate
  distinct := fun _ _ a r hi hj => Fin.ext (unique M s x
    ((at_post M s x D _ a r).mp hi) ((at_post M s x D _ a r).mp hj))

theorem previous_gate (i : Fin t) (a : P) :
    reaches (book M s x D t) i (.gate a) ↔ D.gate a ∈ keys M x i.val s := by
  rw [occurs]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j.val,hj,(at_gate M s x D _ a).mp h⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨⟨n,hn.trans i.isLt⟩,hn,(at_gate M s x D _ a).mpr h⟩

theorem previous_work (i : Fin t) (c : Digest) (u : Nonce) :
    reaches (book M s x D t) i (.work c u) ↔ D.work c u ∈ keys M x i.val s := by
  rw [occurs]
  constructor
  · rintro ⟨j,hj,h⟩
    exact ⟨j.val,hj,(at_work M s x D _ c u).mp h⟩
  · rintro ⟨n,hn,h⟩
    exact ⟨⟨n,hn.trans i.isLt⟩,hn,(at_work M s x D _ c u).mpr h⟩

end CST2.GatePath
#print axioms CST2.GatePath.seen
#print axioms CST2.GatePath.occurs
#print axioms CST2.GatePath.unique
#print axioms CST2.GatePath.current
#print axioms CST2.GatePath.identify
#print axioms CST2.GatePath.at_gate
#print axioms CST2.GatePath.at_work
#print axioms CST2.GatePath.at_post
#print axioms CST2.GatePath.same
#print axioms CST2.GatePath.previous_gate
#print axioms CST2.GatePath.previous_work
