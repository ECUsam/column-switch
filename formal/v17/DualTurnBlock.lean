import DualTurnWire

/-! A switch checks all three endpoint relations and the announced
coefficient. Its input delta and residual identities are linear wiring
facts. They do not assume that any sampled residual vanishes. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.DualTurn.Block
open ReverseBatch ReverseFold ReverseThree ReverseChain HonestRun DrawLaw BatchLaw
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

variable {E Y : Type} [Field E] {N n i k m : ℕ}
  {a : State E Y N} (b : Block a n i k m)

def port := SwitchPort.port b.j

theorem mask : b.port.present = b.f.mask := (b.fg.mask.trans b.gj.mask).symm

def tape : Tape (Fin 34 → E) (Batch E (Fin i) N (28+i)) E :=
  (b.seed, (b.draw,b.scalar,b.extra), b.f.t,b.g.t,b.j.t)

def endpoint :=
  b.f.q.eval 0 + b.f.q.eval 1 = BatchWire.nextClaim b.ν b.leaf b.draw
    (BatchWire.weight (slots i) (shifts b.seed) (b.scalar,b.extra))

def checked : Prop :=
  b.endpoint ∧ accepts b.f b.g b.j ∧ b.f.q.coeff 3 = b.announced ∧
  b.f.q.natDegree ≤ 4 ∧ b.g.q.natDegree ≤ 2 ∧ b.j.q.natDegree ≤ 2 ∧
  b.g.h = 0 ∧ b.g.k = 0 ∧ b.j.h = 0 ∧ b.j.k = 0

def accept := b.checked ∧ ∀ t, b.draw t ∈ a.present

def setup (d : ℕ) := RankFilter.Dist b.j.D d

theorem key (x : Vec E (k+2) × Vec E (k+2)) :
    cubic b.f x = CubicLock.key b.directions b.tape.1 x := by
  unfold cubic CubicLock.key
  dsimp only [tape]
  rw [← b.direction]

theorem batch (h : b.endpoint) :
    ∀ x, ReverseBatch.error a (slots i) shifts (b.flat x) b.tape.1 b.tape.2.1 =
      old b.f x - (b.f.q.eval 0 + b.f.q.eval 1) :=
  BatchWire.batch a (slots i) shifts b.flat b.tape.1 b.tape.2.1 b.f
    b.left b.right b.A b.B b.ν b.leaf b.delta
    (fun x t => b.residual x (b.draw t)) b.weightA b.weightB h

variable [Fintype E]

def parents (T : ℕ) := Restore.parents b.f.D b.f.f b.f.g b.f.mask T

def dataAt (T : ℕ) := data a (slots i) shifts
  (b.flat ∘ pick (b.parents T) (CubicLock.key b.directions) (fun _ => b.announced))

/-- Preserve occurrences even when the static addresses agree. -/
def events (T₀ T : ℕ) : List Prop :=
  [FiveKeys.lock b.directions (b.parents T) b.tape,
   sample (b.dataAt T) T₀ b.tape, cancel (b.dataAt T) b.tape,
   fault b.f T,
   ((b.f.t ≠ 0 ∧ b.f.t ≠ 1) ∧ fault b.g T),
   (((b.f.t ≠ 0 ∧ b.f.t ≠ 1) ∧ (b.g.t ≠ 0 ∧ b.g.t ≠ 1)) ∧ fault b.j T)]

def faults (T₀ T : ℕ) : Prop :=
  FiveKeys.lock b.directions (b.parents T) b.tape ∨
  sample (b.dataAt T) T₀ b.tape ∨ cancel (b.dataAt T) b.tape ∨ charged b.f b.g b.j T

theorem all (T₀ T : ℕ) : b.faults T₀ T ↔ PathEvents.hit (b.events T₀ T) := by
  simp only [events,PathEvents.cons,PathEvents.empty,or_false,faults,charged]

def recover (y : Vec E k) : Option Y :=
  (ReverseThree.run b.f b.g b.j b.fg b.gj y).map b.flat

theorem restore {d T₀ T : ℕ} (lt : d < T) (hd : b.setup d)
    (ha : b.accept) (ok : ¬ b.faults T₀ T) (y : Vec E k)
    (hy : valid b.port T y) :
    ∃ x, b.recover y = some x ∧ valid a T₀ x := by
  have hg := inherit_dist b.gj hd
  have hf := inherit_dist b.fg hg
  let p := ReverseChain.turn b.f b.g b.j a (slots i) shifts b.flat b.directions
    (fun _ => b.announced) b.tape T₀ b.key (b.batch ha.1.1) b.fg b.gj hf hg hd lt
  exact p.back ⟨ha.1.2.1,ha.1.2.2.1,ha.2⟩ ok y ((SwitchPort.valid_port b.j y).mp hy)

def leg (T₀ T d : ℕ) (lt : d < T) : Leg (valid a T₀) (valid b.port T) where
  run := b.recover
  accept := b.accept
  bad := ¬ b.setup d ∨ b.faults T₀ T
  back h ok := b.restore lt (of_not_not fun he => ok (.inl he)) h (fun he => ok (.inr he))

/-- Reuse the closed grammar when the distance and endpoint are known. -/
def prepend {d T₀ T count : ℕ} (lt : d < T) (hd : b.setup d)
    (ha : b.endpoint) (rest : ProtocolPath.Path E b.port T count) :
    ProtocolPath.Path E a T₀ (count+1) :=
  .step b.f b.g b.j a (slots i) shifts b.flat b.directions
    (fun _ => b.announced) b.tape b.key (b.batch ha) b.fg b.gj
    (inherit_dist b.fg (inherit_dist b.gj hd)) (inherit_dist b.gj hd) hd lt rest

end CST2.DualTurn.Block
