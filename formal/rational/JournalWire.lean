import JournalCut
import Mathlib.Tactic.DeriveFintype

/-!
A finite instance of the journal for the two gate tags and their 72-byte
receipts. K labels the remaining addresses or the complete prefix before
a gate. Every address has immutable 256-bit output plus any residual coins.
The layout's address injectivity and uniformity are constructed here.
-/
open Finset
noncomputable section
namespace RationalSwitch.Journal.Wire
open Compose

abbrev Block := Fin (2^64 * 2^256)
abbrev Frame := Fin (2^256 * (2^64 * 2^256))

def input (c : Digest) (u : Nonce) : Block := finProdFinEquiv (u, c)
def frame (c : Digest) (u : Nonce) (d : Digest) : Frame := finProdFinEquiv (d, input c u)

def workBytes (c : Digest) (u : Nonce) : Fin (2^512) :=
  ⟨(input c u).val, (input c u).isLt.trans_le (by decide +kernel)⟩

theorem input_encoding (c : Digest) (u : Nonce) :
    (workBytes c u).val = c.val + 2^256 * u.val ∧
      (workBytes c u).val / 2^320 = 0 := by
  refine ⟨rfl, Nat.div_eq_of_lt ?_⟩
  exact (input c u).isLt.trans_le (by decide +kernel)

theorem frame_encoding (c : Digest) (u : Nonce) (d : Digest) :
    (frame c u d).val = c.val + 2^256 * u.val + 2^320 * d.val := by
  rw [show (2:ℕ)^320 = 2^64 * 2^256 by decide +kernel]
  rfl

inductive Address (K : Type)
  | raw (k : K)
  | start (m : Block)
  | work (m : Block)
  | perm (k : K)
  | key (k : K)
  | gate (k : K) (b : Bool)
  | post (k : K) (b : Bool) (m : Frame)
  | external (k : K)
  deriving DecidableEq, Fintype

variable {K : Type}

def decode : Address K → Code (Address K)
  | .raw _ => .raw
  | .start m => .start (finProdFinEquiv.symm m).2 (finProdFinEquiv.symm m).1
  | .work m => .work (finProdFinEquiv.symm m).2 (finProdFinEquiv.symm m).1
  | .perm _ => .perm
  | .key _ => .key
  | .gate _ b => .gate b
  | .post k b m =>
    let p := finProdFinEquiv.symm m
    let q := finProdFinEquiv.symm p.2
    .post (.gate k b) q.2 q.1 p.1
  | .external _ => .external

theorem decode_frame (k : K) (b : Bool) (c : Digest) (u : Nonce) (d : Digest) :
    decode (.post k b (frame c u d)) = .post (.gate k b) c u d := by
  simp [decode, frame, input]

theorem work_inverse {i : Address K} {c : Digest} {u : Nonce}
    (h : decode i = .work c u) : i = .work (input c u) := by
  cases i <;> simp [decode] at h
  obtain ⟨rfl, rfl⟩ := h
  simp [input]

theorem post_inverse {i g : Address K} {c d : Digest} {u : Nonce}
    (h : decode i = .post g c u d) :
    ∃ k b, g = .gate k b ∧ i = .post k b (frame c u d) := by
  cases i <;> simp [decode] at h
  rename_i k b m
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  exact ⟨k, b, rfl, by simp [frame, input]⟩

variable (aux : Address K → Type)
abbrev Cell (i : Address K) := Digest × aux i

def layout : Layout (Cell aux) where
  code := decode
  start := fun c u => .start (input c u)
  work := fun c u => .work (input c u)
  start_code := by intro c u; simp [decode, input]
  work_code := by intro c u; simp [decode, input]
  canonical := by
    intro i j hi eq
    cases kd : decode i <;> simp only [kd, Code.isWork] at hi
    exact (work_inverse kd).trans (work_inverse (eq.symm.trans kd)).symm
  receipt := by
    intro i j g c u d hi hj
    obtain ⟨k, b, h, rfl⟩ := post_inverse hi
    obtain ⟨k', b', h', rfl⟩ := post_inverse hj
    obtain ⟨rfl, rfl⟩ := Address.gate.inj (h.symm.trans h')
    rfl
  residual := aux
  split := fun _ => Equiv.refl _

theorem threshold (d : Digest) : ((layout aux).low d).val = d.val % 2^64 := rfl

variable {H R : Type} [DecidableEq K] [∀ i, Fintype (aux i)] [∀ i, Nonempty (aux i)]
    (p : Joint.Program (Cell aux) H R)

theorem accepted {w : Tape (Cell aux)} {k : K} {b : Bool}
    {c d : Digest} {u : Nonce}
    (seen : Address.post k b (frame c u d) ∈ calls p w)
    (challenge : (w (.gate k b)).1 = c)
    (digest : (w (.work (input c u))).1 = d)
    (pass : d.val % 2^64 < limit b) :
    (log (layout aux) p w).authorized (.post k b (frame c u d)) b :=
  authorized (layout aux) p (w := w) seen (decode_frame k b c u d) rfl challenge digest pass

theorem journal (t : ℚ) (halt : R) (ht : 0 ≤ t) :
    let h := log (layout aux) (stopped (layout aux) t halt p)
    (∀ w, (h w).Valid t) ∧ Decisions h t :=
  ⟨stopped_valid (layout aux) t halt p ht, stopped_gates (layout aux) t halt p ht⟩

end RationalSwitch.Journal.Wire
