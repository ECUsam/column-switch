import SnapshotBook

/-! A verifier makes its arithmetic decisions from the two sampled
arrays, not from any full matching set. Its first nine rounds need
only the weights and the current claim. This proves agreement with
the extraction-oriented verifier on authenticated openings. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Snapshot
open Journal Joint Compose Merkle Numeric Wire
set_option maxHeartbeats 3000000
set_option maxRecDepth 6800
variable {I H R O B F K : Type} {A : I → Type} [DecidableEq I]
variable {spec : Journal.Layout A} {p : Program A H R}
variable [Field B] [Field F] [Field K] {k l c : Bool}

/-- The first nine verifier rounds never inspect the candidate vector. -/
theorem finish_view {T : Type} {n : ℕ} (a b : State K T n) (u : Rounds K n)
    (hw : a.w = b.w) (hv : a.v = b.v) :
    (finish a u).w = (finish b u).w ∧ (finish a u).v = (finish b u).v := by
  induction n with
  | zero => exact ⟨hw,hv⟩
  | succ n ih =>
    apply ih (advance a (u 0)) (advance b (u 0)) (next u)
    · simp only [advance, data, hw]
    · simp only [advance, data, hv]

variable (m : Machine spec p) (w : Tape A) (codec : Codec B F c)
variable (r : Packet B F K l c) (z : Digest → Pair K)
variable [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Wire.Layout K)

def sampledValue :=
  (∑ i, r.sample.2 i * CST2.Head.obs r.sample (r.form.rows i)) +
    ∑ i, r.η i * CST2.Coordinates.observer F K (Word Bool 5) r.sample.1 (r.heads i)

def verifierMid :=
  finish (⟨W d r.form r.sample r.draw r.η ∘ e.order, 0, sampledValue r⟩ :
    State K (Fin 32) 9) r.early

def verifierState : State K Unit 5 :=
  ⟨fun j => (verifierMid r d e).w ((), e.digit.symm j.1),
   fun j => r.h.coeff (e.digit.symm j.1).val, (verifierMid r d e).v⟩

def terminalCheck :=
  let y := finish (verifierState r d e) r.late
  y.v = y.w ((),()) * y.x ((),())

omit [Algebra B K] [Fintype F] [Fintype K] in
theorem claim_eq (ns : ∀ i, ¬ m.stop w i) (a : Auth m w codec r) :
    sampledValue r = V (sheet m w codec r).page r.form r.sample r.draw r.η := by
  unfold sampledValue V
  congr 1
  exact sum_congr rfl fun j _ => by rw [(head_columns m w codec r ns a j).2]

theorem terminal_iff (ns : ∀ i, ¬ m.stop w i) (a : Auth m w codec r) :
    terminalCheck r d e ↔ terminal d e (sheet m w codec r) := by
  let v : State K (Fin 32) 9 :=
    ⟨W d r.form r.sample r.draw r.η ∘ e.order,0,sampledValue r⟩
  let s := sheet m w codec r
  have hg : (verifierMid r d e).w = (mid d e s).w ∧
      (verifierMid r d e).v = (mid d e s).v :=
    finish_view v (initial d e s) r.early rfl (claim_eq m w codec r ns a)
  have eq : verifierState r d e = finalState d e s := by
    unfold verifierState finalState
    rw [hg.1,hg.2]
    rfl
  unfold terminalCheck
  rw [eq]
  rfl

def linkage :=
  (∀ i, (r.L i).natDegree ≤ 5) ∧ r.g.natDegree < 32 * 32 + 5 * 32 ∧
  (∀ i, (r.L i).eval r.ζ = chi 4 (frontBits (challenges r.early)) (e.block i) * e.basis i) ∧
  r.h.eval r.ζ = ∑ u, chi 5 (backBits (challenges r.early)) (e.digit u) *
    (Tail.block u r.g).eval r.ζ

def equations (x : B) (col : TailColumn B) :=
  (∑ i, r.coins.2 i * ∑ n, r.coins.1 i ^ n.val * (col n * x ^ i.val)) =
    (Good.pack r.reply).eval x ∧
  r.g.eval (algebraMap B K x) = ∑ n, (r.L n).eval ((algebraMap B K x) ^ 32) *
    algebraMap B K (col n)

def tailCheck :=
  ∀ j, equations r (codec.points (r.lateDraw j)) (r.tails j)

omit [Algebra F K] [Fintype F] [Fintype K] in
theorem joint_member (j : Fin (points c)) :
    j ∈ (second e (sheet m w codec r)).joint ↔
      j ∈ (sheet m w codec r).first.page.domain ∧
      equations r (codec.points j) (fun n => (sheet m w codec r).first.page.U n j) := by
  rw [Second.joint, mem_filter, First.S, firstMatches, Good.matchesOn,
    mem_filter, mem_inter, Good.powerWord_apply]
  simp only [and_self, and_assoc]
  rfl

omit [Algebra F K] [Fintype F] [Fintype K] in
theorem tail_iff_checked (ns : ∀ i, ¬ m.stop w i) (a : Auth m w codec r) :
    tailCheck codec r ↔ tailOK e (sheet m w codec r) := by
  apply forall_congr'
  intro j
  change equations r _ _ ↔ r.lateDraw j ∈ (second e (sheet m w codec r)).joint
  obtain ⟨mem,eq⟩ := tail_columns m w codec r ns a j
  rw [joint_member, eq, and_iff_right mem]

/-- Challenge issuance and receipts are separate. No full Page, TailPage,
readout, or equation on unqueried columns is an input to these checks. -/
structure Accepted : Prop where
  verified : Auth m w codec r
  anchor : r.form.z = z r.commitment.1
  checked : front d r.form r.commitment.2
  link : linkage r e
  tail : tailCheck codec r
  endCheck : terminalCheck r d e

variable (key : O → Stage → I) (packets : O → Packet B F K l c)

theorem accepted_iff (ns : ∀ i, ¬ m.stop w i) (o : O) :
    Accepted m w codec (packets o) z d e ↔
      Wire.Accept d e (book m w codec z key packets) o := by
  constructor
  · rintro ⟨a,an,hf,hl,ht,hv⟩
    exact ⟨a,rfl,an,hf,fun j => (head_columns m w codec _ ns a j).1,hl,
      (tail_iff_checked m w codec _ e ns a).mp ht,
      (terminal_iff m w codec _ d e ns a).mp hv⟩
  · intro h
    have a : Auth m w codec (packets o) := h.admitRaw
    exact ⟨a,h.anchor,h.checked,h.link,(tail_iff_checked m w codec _ e ns a).mpr h.tail,
      (terminal_iff m w codec _ d e ns a).mpr h.endCheck⟩

end RationalSwitch.Snapshot
