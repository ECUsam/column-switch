import PathEvents
import WorkNumbers
import FreshLedger

/-! At the last stage the missed sample is the gate test. The independent
coefficient draw and each ordinary challenge have their own nongate fees.
The matching of ordinary packets to local tests uses the grammar and
degree checks, without conditioning the fresh draw on acceptance. -/
open Finset Polynomial
open scoped Classical
noncomputable section
namespace CST2.EndFees
open Tensor HonestRun HonestEnd ReverseBatch ProtocolPath TapeFees WorkNumbers
set_option maxHeartbeats 5300000
set_option maxRecDepth 7200

def ok (r : Profile) := decide (
  0 < r.last.n ∧
  ((((r.last.T-1:ℕ):ℚ)/r.last.n)^r.last.s = sampling r.last) ∧
  sampling r.last ≤ xi r ∧
  sampling r.last * (r.last.g:ℚ) / ((2^64:ℕ):ℚ) ≤ alpha r ∧
  1 / ((q r ^ 3:ℕ):ℚ) ≤ beta r ∧ 2 / ((q r ^ 3:ℕ):ℚ) ≤ beta r)

theorem checked : profiles.all ok = true := by decide +kernel

variable {r : Profile}

theorem prices (hr : r ∈ profiles) :
    0 < r.last.n ∧
    ((((r.last.T-1:ℕ):ℚ)/r.last.n)^r.last.s = sampling r.last) ∧
    sampling r.last ≤ xi r ∧
    sampling r.last * (r.last.g:ℚ) / ((2^64:ℕ):ℚ) ≤ alpha r ∧
    1 / ((q r ^ 3:ℕ):ℚ) ≤ beta r ∧ 2 / ((q r ^ 3:ℕ):ℚ) ≤ beta r :=
  of_decide_eq_true (List.all_eq_true.mp checked r hr)

variable {E Y : Type} [Field E] [Fintype E] {k n s T : ℕ}

def sample (a : State E Y n) (x : Y) (hr : r ∈ profiles)
    (hn : n = r.last.n) (hs : s = r.last.s) (ht : T = r.last.T) :
    Fee (Fin s → Fin n) where
  test := ReverseEnd.miss a T x
  amount := sampling r.last
  bound := by
    obtain ⟨hp,he,_⟩ := prices hr
    have hn' : 0 < n := hn.symm ▸ hp
    refine le_trans (ReverseEnd.sampling a T x hn') ?_
    rw [hn,hs,ht,he]

def cancel (a : State E Y n) (x : Y) (d : Fin s → Fin n) : Fee (Fin s → E) where
  test := ReverseEnd.cancel a x d
  amount := 1 / (Fintype.card E:ℚ)
  bound := ReverseEnd.cancellation a x d

/-- A malformed degree is rejected and requires no probabilistic charge. -/
def quadratic (x w : Vec E (k+1)) (g : E[X]) : Fee E where
  test := fun z => g.natDegree ≤ 2 ∧ accident x w g z
  amount := 2 / (Fintype.card E:ℚ)
  bound := by
    by_cases h : g.natDegree ≤ 2
    · simp only [h,true_and]
      exact accident_prob x w g h
    · simp [h,ProductAverage.prob]
      exact div_nonneg (by norm_num) (Nat.cast_nonneg _)

def rounds : (k : ℕ) → Vec E k → Vec E k → List (Packet E) → List (Fee E × E)
  | k+1,x,w,f::fs => (quadratic x w f.g,f.challenge) ::
    rounds k (fold f.challenge x) (fold f.challenge w) fs
  | _,_,_,_ => []

theorem amounts (k : ℕ) (x w : Vec E k) (fs : List (Packet E)) (hr : r ∈ profiles)
    (hq : Fintype.card E = q r ^ 3) :
    ∀ z ∈ rounds k x w fs, z.1.amount ≤ beta r := by
  induction k generalizing fs with
  | zero => simp [rounds]
  | succ k ih =>
    cases fs with
    | nil => simp [rounds]
    | cons f fs =>
      intro z hz
      rw [rounds,List.mem_cons] at hz
      rcases hz with rfl | hz
      · change 2 / (Fintype.card E:ℚ) ≤ beta r
        rw [hq]
        exact (prices hr).2.2.2.2.2
      · exact ih _ _ _ z hz

theorem match_rounds (k : ℕ) (x w : Vec E k) (fs : List (Packet E)) (t : Word E k) (ν v : E)
    (ho : ordinary k t fs) (hc : checks fs ν v) :
    PathEvents.endTests k x w fs = (rounds k x w fs).map (fun z => z.1.test z.2) := by
  induction k generalizing fs ν with
  | zero => simp [PathEvents.endTests,rounds]
  | succ k ih =>
    cases fs with
    | nil => simp [PathEvents.endTests,rounds]
    | cons f fs =>
      rw [ordinary] at ho
      rw [checks] at hc
      have hg := hc.1
      rw [ho.1] at hg
      have hd : f.g.natDegree ≤ 2 := hg
      have h := ih (fold f.challenge x) (fold f.challenge w) fs
        (show E × Word E k from t).2 _ ho.2.2.2 hc.2.2.2.2
      rw [PathEvents.endTests,rounds,List.map_cons,h]
      simp only [quadratic,hd,true_and]

theorem terminal (a : State E (Vec E k) n) (d : Fin s → Fin n) (x w : Vec E k)
    (η : Fin s → E) (ν : E) (t : Word E k) (fs : List (Packet E))
    (wire : ReverseEnd.total a x d η = HonestBatch.dot w x - ν)
    (hr : r ∈ profiles) (hq : Fintype.card E = q r ^ 3)
    (hn : n = r.last.n) (hs : s = r.last.s) (ht : T = r.last.T)
    (ha : (program (Path.last (T:=T) a d x w η ν t fs wire)).accept) :
    let f := sample a x hr hn hs ht
    let b := cancel a x d
    let l := rounds k x w fs
    f.amount ≤ xi r ∧ f.amount * (r.last.g:ℚ) / ((2^64:ℕ):ℚ) ≤ alpha r ∧
    b.amount ≤ beta r ∧ (∀ z ∈ l, z.1.amount ≤ beta r) ∧
    PathEvents.events (Path.last (T:=T) a d x w η ν t fs wire) =
      f.test d :: b.test η :: l.map (fun z => z.1.test z.2) := by
  obtain ⟨_,_,h₁,h₂,h₃,_⟩ := prices hr
  refine ⟨h₁,h₂,?_,amounts k x w fs hr hq,?_⟩
  · change 1 / (Fintype.card E:ℚ) ≤ beta r
    rw [hq]
    exact h₃
  · change ReverseEnd.accepted d a x w ν t fs at ha
    rw [PathEvents.events,match_rounds k x w fs t ν _ ha.2.1 ha.2.2]
    rfl

/-- Transport any local certificate to a ledger slot. The caller supplies
the deterministic identification of its alphabet and update semantics. -/
theorem pay {J Z : Type} [DecidableEq J] {B : J → Type} [∀ i, Fintype (B i)]
    [Fintype Z] (A : (∀ i, B i) → Prop) (k : J) (w : ∀ i, B i)
    (e : B k ≃ Z) (f : Fee Z) {c : ℚ} (h : f.amount ≤ c)
    (he : ∀ y, A (Function.update w k y) → f.test (e y)) :
    FreshLedger.paid A c k w :=
  ⟨⟨fun y => f.test (e y), f.amount, (TapeFees.rename e f.test).le.trans f.bound⟩, h, he⟩

end CST2.EndFees
#print axioms CST2.EndFees.checked
#print axioms CST2.EndFees.prices
#print axioms CST2.EndFees.amounts
#print axioms CST2.EndFees.match_rounds
#print axioms CST2.EndFees.terminal
#print axioms CST2.EndFees.pay
