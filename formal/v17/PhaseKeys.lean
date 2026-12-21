import PhaseRule

/-! An accepted request in the execution census. Gate receipts use the
actual 256-bit challenge, the chosen nonce and the actual work digest.
Its position is recovered from the first machine read, regardless of
the order in which the verifier replayed the transcript. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseKeys
open GatePath GateReceipt FreshOrder WorkNumbers PhaseRule ProfileLedger
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

inductive StageId (r : Profile)
  | terminal
  | adjacent (o a : Stage) (h : (o,a) ∈ StageFees.adjacent r)

def tariff {r : Profile} : StageId r → ℚ × ℕ
  | .terminal => (sampling r.last,r.last.g)
  | .adjacent o _ _ => (StageFees.eta r o,o.g)

variable {J P H : Type} [DecidableEq J] {Y : J → Type} {t : ℕ} {r : Profile}

/-- In particular the context used to interpret a key cannot inspect
the current answer, even when another opening reuses the same key. -/
abbrev Other (Y : J → Type) (k : J) := ∀ j : J, j ≠ k → Y j

def erase (k : J) (x : ∀ j, Y j) : Other Y k := fun j _ => x j

theorem independent (k : J) (x : ∀ j, Y j) (z : Y k) :
    erase k (Function.update x k z) = erase k x := by
  funext j hj
  exact Function.update_of_ne hj _ _

def charge (D : Codec P Y) (r : Profile) (k : J) : ℚ :=
  match D.decode k with
  | .post p _ => (D.rate p).1
  | _ => beta r

structure Desk (D : Codec P Y) (r : Profile) where
  stage : P → StageId r
  price : ∀ p, D.rate p = tariff (stage p)
  test : ∀ k, Other Y k → Y k → Prop
  law : ∀ k ctx, Rule (Y k) r (test k ctx) (charge D r k)

variable (M : Machine Y H) (s : H) (D : Codec P Y) (w : ∀ j, Y j)

def issued (p : P) (u : Nonce) : Receipt :=
  let c := (D.challenge p (w (D.gate p))).1
  ⟨c,u,(D.digest c u (w (D.work c u))).1⟩

inductive Checked : J → Prop
  | ordinary {k} (h : D.decode k = .ordinary) : Checked k
  | gated (p : P) (u : Nonce)
      (pass : (low (issued D w p u).digest).val < (D.rate p).2) :
      Checked (D.post p (issued D w p u))

theorem valid_key {k : J} (h : Checked D w k) :
    validSlot (book M s w D t) (D.decode k) := by
  cases h with
  | ordinary h => rw [h]; exact True.intro
  | gated p u pass =>
    rw [(D.post_iff _ p (issued D w p u)).mpr rfl]
    exact ⟨rfl,rfl,pass⟩

structure Use (t : ℕ) where
  key : J
  touched : key ∈ keys M w t s
  checked : Checked D w key

variable (a : Use M s D w t)

theorem found : ∃ i : Fin t, fresh M s w i.val a.key := by
  obtain ⟨j,hj,h⟩ := (occurs M s w t a.key).mp a.touched
  exact ⟨⟨j,hj⟩,h⟩

def index : Fin t := Classical.choose (found M s D w a)

theorem exact_key : fresh M s w (index M s D w a).val a.key :=
  Classical.choose_spec (found M s D w a)

theorem first_slot {i : Fin t} (h : fresh M s w i.val a.key) :
    index M s D w a = i :=
  Fin.ext (unique M s w (exact_key M s D w a) h)

theorem tag : validSlot (book M s w D t) (slot M s w D (index M s D w a).val) := by
  rw [current M s w D (exact_key M s D w a)]
  exact valid_key M s D w a.checked

theorem index_inj (f : Fin 5 → Use M s D w t)
    (h : Function.Injective (fun u => (f u).key)) :
    Function.Injective (fun u => index M s D w (f u)) := by
  intro u v huv
  have hu := (exact_key M s D w (f u)).1
  change index M s D w (f u) = index M s D w (f v) at huv
  rw [huv] at hu
  exact h (Option.some.inj (hu.symm.trans (exact_key M s D w (f v)).1))

def challenge (A : Desk D r) (k : J) := A.test k (erase k w) (w k)

def marked (A : Desk D r) (i : Fin t) :=
  ∃ a : Use M s D w t, index M s D w a = i ∧ challenge D w A a.key

theorem replay (A : Desk D r) {i : Fin t} {k : J}
    (h : fresh M s w i.val k) (y : Y k)
    (m : marked M s D (Function.update w k y) A i) :
    A.test k (erase k w) y := by
  let z := Function.update w k y
  have he : GateOrder.state M z i.val s = GateOrder.state M w i.val s :=
    congrArg Prod.snd (GateOrder.unchanged M h.2 y)
  obtain ⟨a,hi,ha⟩ := m
  have hp := (exact_key M s D z a).1
  rw [hi,he] at hp
  have hk : a.key = k := Option.some.inj (hp.symm.trans h.1)
  unfold challenge at ha
  rw [hk,independent,Function.update_self] at ha
  exact ha

end CST2.PhaseKeys
#print axioms CST2.PhaseKeys.independent
#print axioms CST2.PhaseKeys.valid_key
#print axioms CST2.PhaseKeys.found
#print axioms CST2.PhaseKeys.exact_key
#print axioms CST2.PhaseKeys.first_slot
#print axioms CST2.PhaseKeys.tag
#print axioms CST2.PhaseKeys.index_inj
#print axioms CST2.PhaseKeys.replay
