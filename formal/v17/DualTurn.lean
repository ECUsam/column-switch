import DualTurnBlock

/-! The Hybrid verifier's two switches, with the physical row counts,
thresholds, challenge counts, and vector lengths. The two endpoint
checks use the opened scalars on the wire. Only after authentication
are those scalars replaced by the frozen entries. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.DualTurn
open ReverseBatch ReverseFold ReverseThree ReverseChain HonestRun
set_option maxHeartbeats 4800000
set_option maxRecDepth 14000

variable {E Y : Type} [Field E] {N n i k m : ℕ}

/-- Endpoint and polynomial checks before the verifier authenticates the old columns. -/
def Block.onWire {a : State E Y N} (b : Block a n i k m) (x : Fin (28+i) → E) :=
  b.f.q.eval 0 + b.f.q.eval 1 =
    b.ν + ∑ t, BatchWire.weight (slots i) (shifts b.seed) (b.scalar,b.extra) t * x t ∧
  accepts b.f b.g b.j ∧ b.f.q.coeff 3 = b.announced ∧
  b.f.q.natDegree ≤ 4 ∧ b.g.q.natDegree ≤ 2 ∧ b.j.q.natDegree ≤ 2 ∧
  b.g.h = 0 ∧ b.g.k = 0 ∧ b.j.h = 0 ∧ b.j.k = 0

theorem Block.onWire_checked {a : State E Y N} (b : Block a n i k m)
    {x : Fin (28+i) → E} (ha : b.onWire x) (h : ∀ r, b.leaf (b.draw r) = x r) :
    b.checked := by
  have ex : x = fun r => b.leaf (b.draw r) := (funext h).symm
  rw [ex] at ha
  exact ha

theorem Block.zero_residual {a : State E Y N} (b : Block a n i k m) (u : Fin N) :
    a.residual (b.flat (0,0)) u = - b.leaf u := by
  rw [b.residual]
  simp

/-- The output state of the first block is literally the input of the second. -/
structure Switches (a : State E Y 65536) where
  first : Block a 32768 80 11 16384
  second : Block first.port 8192 13 8 2048
  secondZero : second.flat (0,0) = 0

variable {a : State E Y 65536} (s : Switches a)

def Switches.port : State E (Vec E 8) 8192 := s.second.port

def Switches.checked := s.first.checked ∧ s.second.checked

def Switches.accept := s.first.accept ∧ s.second.accept

def Switches.setup := s.first.setup 2283 ∧ s.second.setup 293

def Switches.onWire (x : Fin 108 → E) (y : Fin 41 → E) :=
  s.first.onWire x ∧ s.second.onWire y

theorem Switches.onWire_checked {x : Fin 108 → E} {y : Fin 41 → E} (ha : s.onWire x y)
    (h₁ : ∀ r, s.first.leaf (s.first.draw r) = x r)
    (h₂ : ∀ r, s.second.leaf (s.second.draw r) = y r) : s.checked :=
  ⟨s.first.onWire_checked ha.1 h₁, s.second.onWire_checked ha.2 h₂⟩

theorem Switches.authenticated (h : s.checked)
    (h₁ : ∀ r, s.first.draw r ∈ a.present)
    (h₂ : ∀ r, s.second.draw r ∈ s.first.port.present) : s.accept :=
  ⟨⟨h.1,h₁⟩,⟨h.2,h₂⟩⟩

/-- The second block's old scalar comes from the third contraction of
the first block, even at indices outside the mask. -/
theorem Switches.second_value (u : Fin 32768) :
    s.second.leaf u = (1-s.first.j.t) • s.first.j.f u + s.first.j.t • s.first.j.g u := by
  have h := s.second.zero_residual u
  rw [s.secondZero] at h
  change s.first.j.D u 0 - _ = _ at h
  rw [map_zero,zero_sub] at h
  exact (neg_inj.mp h).symm

variable [Fintype E]

def Switches.leg : Leg (valid a 30920) (valid s.port 640) :=
  ReverseChain.bind (s.first.leg 30920 4608 2283 (by decide))
    (s.second.leg 4608 640 293 (by decide))

def Switches.events : List Prop :=
  s.first.events 30920 4608 ++ s.second.events 4608 640

theorem Switches.count : s.events.length = 12 := rfl

theorem Switches.accept_iff : s.leg.accept ↔ s.accept := Iff.rfl

theorem Switches.all : s.leg.bad ↔ ¬s.setup ∨ PathEvents.hit s.events := by
  change ((¬s.first.setup 2283 ∨ s.first.faults 30920 4608) ∨
    (¬s.second.setup 293 ∨ s.second.faults 4608 640)) ↔ _
  have appendHit (u v : List Prop) :
      PathEvents.hit (u ++ v) ↔ PathEvents.hit u ∨ PathEvents.hit v := by
    simp only [PathEvents.hit, List.mem_append, or_and_right, exists_or]
  rw [Switches.events,appendHit,← Block.all,← Block.all,Switches.setup,not_and_or]
  exact or_or_or_comm

theorem Switches.recover {y : Vec E 8} (hy : valid s.port 640 y)
    (hd : s.setup) (ha : s.accept) (ok : ¬ PathEvents.hit s.events) :
    ∃ x, (s.second.recover y).bind s.first.recover = some x ∧ valid a 30920 x :=
  s.leg.back (s.accept_iff.mpr ha) (fun e => (s.all.mp e).elim (· hd) ok) y hy

def Switches.path (hd : s.setup) (ha : s.accept)
    (rest : ProtocolPath.Path E s.port 640 0) : ProtocolPath.Path E a 30920 2 :=
  s.first.prepend (T:=4608) (by decide) hd.1 ha.1.1.1
    (s.second.prepend (T:=640) (by decide) hd.2 ha.2.1.1 rest)

end CST2.DualTurn
