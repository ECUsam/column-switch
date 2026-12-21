import WorkNumbers
import MotherBudget

/-!
Local charges from Appendix D.3.  The measured configuration uses the DKT
scalar list input.  Four other schedules replace that input by the elementary
Johnson bound and keep both tails.  They describe distinct fixed profiles.
The scalar bounds enter here as numerical caps.  Proving membership, the
conditional switch estimates and the composition step is separate.
-/
namespace CST2.HybridLocal
open CST2.WorkBudget (K H C)
open CST2.WorkNumbers (Stage sampling maximum pairsQ)
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000

inductive Profile where
  | hybrid
  | j117
  | j118
  | j115
  | j108
  deriving DecidableEq

def head : Profile → MotherBudget.Head
  | .hybrid => MotherBudget.hybrid
  | _ => ⟨65536, 32768, 16385, 5, 14⟩

def firstGate : ℕ := 8083118338527113

def first (r : Profile) : Stage :=
  let (s, g) := match r with
    | .hybrid => (108, firstGate)
    | .j117 => (117, firstGate)
    | .j118 => (118, firstGate)
    | .j115 => (115, firstGate / 4)
    | .j108 => (108, 2^44)
  ⟨(head r).n, 16384, (head r).T, (head r).L, s, g⟩

def middle : Stage := ⟨32768, 2048, 4608, 2426, 41, 4047105660233115⟩
def last : Stage := ⟨8192, 256, 640, 3754, 32, 13428962011874402⟩

def Q (p : ℕ) : ℚ := (p : ℚ)^6

/-- The crossing charge is absent on the terminal table. -/
def etas (p : ℕ) (r : Profile) : List (ℚ × ℕ) :=
  [(sampling (first r) + 28/Q p + 16/K, (first r).g),
   (sampling middle + 28/Q p + 16/K, middle.g),
   (sampling last, last.g)]

def alpha (p : ℕ) (r : Profile) : ℚ :=
  maximum ((etas p r).map (fun x => x.1*x.2/H))

def xi (p : ℕ) (r : Profile) : ℚ := maximum ((etas p r).map Prod.fst)

/-- Both switches use the 1/128 scale, with respective degrees 4, 2, 2.
The first three fees carry the reserves for the next step. -/
def fees (p : ℕ) (s : Stage) : List ℚ :=
  [pairsQ s.L * (8*(s.k:ℚ)+1)/Q p + 11/(32*K),
   (2^60/128 + 2 + 4*s.L)/Q p + 9/(32*K),
   (2^60/128 + 2 + 2*s.L)/Q p + 9/(32*K),
   (3*2^61/128 + 2 + 2*s.L)/Q p]

def anchor (p : ℕ) (r : Profile) : ℚ :=
  let h := head r
  (MotherBudget.anchorNum p h (2^40) (h.a+h.b) h.b : ℚ) /
    MotherBudget.anchorDen p h (2^40)

def projection (p : ℕ) (r : Profile) : ℚ :=
  (MotherBudget.projNum p (head r) (2^40) : ℚ) / MotherBudget.projDen p (head r)

def nongated (p : ℕ) (r : Profile) : List ℚ :=
  [anchor p r, projection p r, 1/Q p, 2/Q p] ++ fees p middle ++ fees p last

def beta (p : ℕ) (r : Profile) : ℚ := maximum (nongated p r)

/-- Every term of a local fee list is covered, including coinciding maxima. -/
theorem member_le {v : ℚ} {l : List ℚ} (hv : v ∈ l) : v ≤ maximum l := by
  induction l with
  | nil => simp at hv
  | cons a l ih =>
    change v ≤ max a (maximum l)
    rcases List.mem_cons.mp hv with h | h
    · subst v
      exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem gated {p : ℕ} {r : Profile} {e : ℚ} {g : ℕ} (h : (e,g) ∈ etas p r) :
    e * g / H ≤ alpha p r ∧ e ≤ xi p r := by
  exact ⟨member_le (List.mem_map.mpr ⟨(e,g),h,rfl⟩),
    member_le (List.mem_map.mpr ⟨(e,g),h,rfl⟩)⟩

theorem key {p : ℕ} {r : Profile} {e : ℚ} (h : e ∈ nongated p r) :
    e ≤ beta p r := member_le h

theorem admissible (p : ℕ) (r : Profile) (hp : p = 2013265921 ∨ p = 2130706433) :
    0 < MotherBudget.anchorDen p (head r) (2^40) ∧
    0 < MotherBudget.projDen p (head r) ∧
    0 < Q p ∧
    (∀ s ∈ [first r, middle, last], 28 ≤ s.s ∧ 0 < s.T ∧ s.T < s.n ∧
      2^44 ≤ s.g ∧ s.g < 2^64) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hp with rfl | rfl <;> cases r <;> decide +kernel
  · rcases hp with rfl | rfl <;> cases r <;> decide +kernel
  · rcases hp with rfl | rfl <;> decide +kernel
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · cases r <;> decide +kernel
    · decide +kernel
    · decide +kernel

/-- The measured gates and the original local cap. -/
theorem main_alpha (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) :
    K * alpha p .hybrid ≤ 874/1000 := by
  rcases hp with rfl | rfl <;> decide +kernel

/-- The 118-draw parameter retains the old local cap.  The 117-draw
parameter uses the same first gate, but requires the joint accounting. -/
theorem johnson_cap (p : ℕ) (hp : p = 2013265921 ∨ p = 2130706433) :
    K * alpha p .j118 ≤ 874/1000 ∧
    9012/10000 < K * alpha p .j117 ∧ K * alpha p .j117 < 9013/10000 := by
  rcases hp with rfl | rfl <;> decide +kernel

/-- Scaled costs for the shared-compression composition on both primes. -/
theorem bounds (p : ℕ) (r : Profile) (hp : p = 2013265921 ∨ p = 2130706433) :
    0 ≤ alpha p r ∧ 0 ≤ beta p r ∧ 0 ≤ xi p r ∧
    K * alpha p r ≤ 1 ∧ K * beta p r < 343750247/1000000000 ∧
    K * xi p r * (1 + H*K) / C < 1/10^12 := by
  rcases hp with rfl | rfl <;> cases r <;> decide +kernel

end CST2.HybridLocal
#print axioms CST2.HybridLocal.member_le
#print axioms CST2.HybridLocal.gated
#print axioms CST2.HybridLocal.key
#print axioms CST2.HybridLocal.admissible
#print axioms CST2.HybridLocal.main_alpha
#print axioms CST2.HybridLocal.johnson_cap
#print axioms CST2.HybridLocal.bounds
