import VerifiedAppendix
import Mathlib.Tactic.IntervalCases
import WorkNumbers
import TapeFees

/-! Align the two independent certificate sets. Each adjacent pair
selects the old sample, the new direction dimension and its rank
threshold. Bounds are on a whole key, including the crossing charge. -/
open Finset
noncomputable section
namespace CST2.StageFees
open WorkNumbers TapeFees
set_option maxHeartbeats 4400000
set_option maxRecDepth 6800

def adjacent (r : Profile) :=
  (r.head :: r.middle).zip (r.middle ++ [r.last])

def rank (r : Profile) (s : Stage) : ℕ :=
  if !r.packed then (if s.k = 4096 then 4470 else if s.k = 512 then 581 else 78)
  else if s.k = 4096 then 4486 else if s.k = 512 then 585 else if s.k = 64 then 79
  else if s.k = 2048 then 2432 else 304

def seeds (r : Profile) (s : Stage) : ℕ :=
  if r.packed && s.k != 64 then 34 else 27

def size (r : Profile) := (q r)^3

def row (r : Profile) (s : Stage) : CertCheck.Profile :=
  ⟨r.packed,size r,s.n,rank r s,s.T,s.L,seeds r s,s.k⟩

def eqRow (x y : CertCheck.Profile) : Bool :=
  x.packed == y.packed && x.Q == y.Q && x.n == y.n && x.Z == y.Z &&
    x.T == y.T && x.L == y.L && x.R == y.R && x.k == y.k

theorem same (x y : CertCheck.Profile) (h : eqRow x y = true) : x = y := by
  cases x; cases y
  simp only [eqRow,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

def eta (r : Profile) (o : Stage) := sampling o + 28/Q r + 16/WorkBudget.K

def amount (r : Profile) (o s : Stage) (i : ℕ) : ℚ :=
  cap (pairsQ s.L * ((o.k+1:ℕ):ℚ) / size r) (FiveKeys.old o.T o.n o.s)
    (size r) (FoldRule.charge r.packed (size r) s.k (seeds r s) s.L) i

def ok (r : Profile) (o s : Stage) : Bool :=
  CertCheck.profiles.any (eqRow (row r s)) &&
  decide (o.k = 8*s.k ∧ 28 ≤ o.s ∧ 0 < o.n ∧ rank r s < s.T ∧ s.T ≤ s.n ∧
    (seeds r s = 27 ∨ seeds r s = 34) ∧
    0 ≤ eta r o ∧ eta r o ≤ xi r ∧ eta r o * (o.g:ℚ) / ((2^64:ℕ):ℚ) ≤ alpha r ∧
    amount r o s 1 = eta r o ∧
    amount r o s 0 ≤ beta r ∧ amount r o s 2 ≤ beta r ∧
    amount r o s 3 ≤ beta r ∧ amount r o s 4 ≤ beta r)

theorem checked : profiles.all (fun r => (adjacent r).all (fun a => ok r a.1 a.2)) = true := by
  decide +kernel

variable {r : Profile} {o s : Stage}

set_option maxHeartbeats 180000 in
theorem verified (hr : r ∈ profiles) (h : (o,s) ∈ adjacent r) :
    row r s ∈ CertCheck.profiles ∧
    o.k = 8*s.k ∧ 28 ≤ o.s ∧ 0 < o.n ∧ rank r s < s.T ∧ s.T ≤ s.n ∧
    (seeds r s = 27 ∨ seeds r s = 34) ∧
    0 ≤ eta r o ∧ eta r o ≤ xi r ∧ eta r o * (o.g:ℚ) / ((2^64:ℕ):ℚ) ≤ alpha r ∧
    amount r o s 1 = eta r o ∧
    amount r o s 0 ≤ beta r ∧ amount r o s 2 ≤ beta r ∧
    amount r o s 3 ≤ beta r ∧ amount r o s 4 ≤ beta r := by
  have allrows := checked
  simp only [List.all_eq_true] at allrows
  have hh := allrows r hr (o,s) h
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at hh
  obtain ⟨⟨v,hv,he⟩,ha⟩ := hh
  rw [← same _ v he] at hv
  exact ⟨hv,ha⟩

theorem original {m Q R N T S k L : ℕ}
    (hm : m = o.k) (hQ : Q = size r) (hR : R = seeds r s)
    (hn : N = o.n) (ht : T = o.T) (hs : S = o.s) (hk : k = s.k) (hl : L = s.L) (i : ℕ) :
    cap (FiveKeys.sigma L m Q) (FiveKeys.old T N S)
      Q (FoldRule.charge r.packed Q k R L) i = amount r o s i := by
  simp only [FiveKeys.sigma,hm,hQ,hR,hn,ht,hs,hk,hl,amount,pairsQ_eq]

theorem paid (hr : r ∈ profiles) (h : (o,s) ∈ adjacent r) (i : ℕ) (hi : i ≤ 4) :
    amount r o s i ≤ (if i = 1 then eta r o else beta r) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,b,c,d,e⟩ := verified hr h
  interval_cases i
  · exact b
  · exact a.le
  · exact c
  · exact d
  · exact e

end CST2.StageFees
#print axioms CST2.StageFees.same
#print axioms CST2.StageFees.checked
#print axioms CST2.StageFees.verified
#print axioms CST2.StageFees.original
#print axioms CST2.StageFees.paid
