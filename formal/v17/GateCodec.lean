import GatePath
import Mathlib.Data.Fintype.Sum

/-! A concrete instance of the typed first-use codec. Other controls,
the post stream, and the unused part of the gate challenge are parameters.
The 256-bit digest is split by its low 64 bits, in little-endian order. -/
namespace CST2.GateCodec
open GateReceipt
set_option maxRecDepth 5000

abbrev Input (P R : Type) :=
  P ⊕ (Digest × Nonce) ⊕ (P × Digest × Nonce × Digest) ⊕ R

variable {P R : Type}

def decode : Input P R → Kind P
  | .inl p => .gate p
  | .inr (.inl (c,u)) => .work c u
  | .inr (.inr (.inl (p,c,u,d))) => .post p ⟨c,u,d⟩
  | .inr (.inr (.inr _)) => .ordinary

def receiptKey (p : P) (r : Receipt) : Input P R :=
  .inr (.inr (.inl (p,r.challenge,r.nonce,r.digest)))

theorem parse_gate (k : Input P R) (p : P) :
    decode k = .gate p ↔ k = .inl p := by
  rcases k with a|⟨c,u⟩|⟨b,c,u,d⟩|r <;> simp [decode]

theorem parse_work (k : Input P R) (c : Digest) (u : Nonce) :
    decode k = .work c u ↔ k = .inr (.inl (c,u)) := by
  rcases k with a|⟨c',u'⟩|⟨b,c',u',d⟩|r <;> simp [decode]

theorem parse_post (k : Input P R) (p : P) (r : Receipt) :
    decode k = .post p r ↔ k = receiptKey p r := by
  rcases r with ⟨a,b,d⟩
  rcases k with q|⟨c,u⟩|⟨q,c,u,d'⟩|r <;> simp [decode,receiptKey]

def split : Digest ≃ Nonce × Fin (2^192) where
  toFun d := (low d,⟨d.val / 2^64, by have h := d.isLt; omega⟩)
  invFun x := ⟨x.1.val + 2^64 * x.2.val, by
    have h₁ := x.1.isLt
    have h₂ := x.2.isLt
    omega⟩
  left_inv d := Fin.ext (Nat.mod_add_div d.val (2^64))
  right_inv x := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · change (x.1.val + 2^64 * x.2.val) % 2^64 = x.1.val
      have h := x.1.isLt
      omega
    · change (x.1.val + 2^64 * x.2.val) / 2^64 = x.2.val
      have h := x.1.isLt
      omega

theorem little (d : Digest) : (split d).1 = low d := rfl

variable (rest : P → ℕ) (after : P → Type) (other : R → Type)

def outputs : Input P R → Type
  | .inl p => Digest × Fin (rest p)
  | .inr (.inl _) => Digest × Fin 1
  | .inr (.inr (.inl px)) => after px.1
  | .inr (.inr (.inr k)) => other k

def codec [DecidableEq (Input P R)] (pos : ∀ a, 0 < rest a) (rate : P → ℚ × ℕ) :
    GatePath.Codec P (outputs rest after other) where
  decode := decode
  gate := .inl
  work := fun c u => .inr (.inl (c,u))
  post := receiptKey
  gate_iff := parse_gate
  work_iff := parse_work
  post_iff := parse_post
  rest := rest
  pos := pos
  challenge _ := Equiv.refl _
  digest _ _ := Equiv.refl _
  parts := split
  little := little
  rate := rate

end CST2.GateCodec
#print axioms CST2.GateCodec.parse_gate
#print axioms CST2.GateCodec.parse_work
#print axioms CST2.GateCodec.parse_post
#print axioms CST2.GateCodec.little
