import V17PathDefs
import V17PathSort
import Mathlib.Tactic.Positivity

/-! A trace is described by its input list, initial state, all answer
symbols and the center. Truncating the list does not change any state
before the cut. The simultaneous multiplicative bound implies the
corresponding logarithmic inequality at every positive cut. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Trace
open V17Path
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

variable {S B Y : Type} {n m : ℕ} {c : ℝ}
    (next : S → Fin n → Fin m → B → Y → S)
    (Z : S → Fin n → Fin m → B → Y → ℝ)
    (w : Fin n → B) (y : Fin n → Y) (s : S) (l : List (Step n m))

def advance (q : S) (a : Step n m) := next q a.1 a.2 (w a.1) (y a.1)

def pre (i : ℕ) := (l.take i).foldl (advance next w y) s

def logAt (i : ℕ) := if h : i < l.length then
    Real.log (Z (pre next w y s l i) l[i].1 l[i].2 (w l[i].1) (y l[i].1))
  else 0

theorem pre_zero : pre next w y s l 0 = s := by simp [pre]

theorem pre_succ (i : ℕ) (hi : i < l.length) :
    pre next w y s l (i+1) =
      next (pre next w y s l i) l[i].1 l[i].2 (w l[i].1) (y l[i].1) := by
  rw [pre,List.take_succ_eq_append_getElem hi,List.foldl_append]
  rfl

theorem logAt_eq (i : ℕ) (hi : i < l.length) :
    logAt next Z w y s l i =
      Real.log (Z (pre next w y s l i) l[i].1 l[i].2 (w l[i].1) (y l[i].1)) := by
  rw [logAt,dite_eq_left hi]

theorem append (a : Step n m) :
    product next Z w y s (l ++ [a]) = product next Z w y s l *
      Z (l.foldl (advance next w y) s) a.1 a.2 (w a.1) (y a.1) := by
  induction l generalizing s with
  | nil => simp [product]
  | cons b l ih =>
    simp only [List.cons_append,product_cons,ih,List.foldl_cons,advance,mul_assoc]

theorem trace (hz : ∀ (i : ℕ) (hi : i < l.length),
    0 < Z (pre next w y s l i) l[i].1 l[i].2 (w l[i].1) (y l[i].1))
    (v : ℕ) (hl : v ≤ l.length) :
    0 < product next Z w y s (l.take v) ∧
    ∑ i ∈ range v, logAt next Z w y s l i =
      Real.log (product next Z w y s (l.take v)) := by
  induction v with
  | zero => simp [product]
  | succ i ih =>
    have hi : i < l.length := hl
    obtain ⟨pos,eq⟩ := ih hi.le
    have step : product next Z w y s (l.take (i+1)) =
        product next Z w y s (l.take i) *
          Z (pre next w y s l i) l[i].1 l[i].2 (w l[i].1) (y l[i].1) := by
      rw [List.take_succ_eq_append_getElem hi]
      exact append next Z w y s (l.take i) l[i]
    rw [step,Real.log_mul pos.ne' (hz i hi).ne',sum_range_succ,eq,logAt_eq _ _ _ _ _ _ i hi]
    exact ⟨mul_pos pos (hz i hi),rfl⟩

theorem prefix_bound (hg : Good next Z s c w) (hd : (l.map Prod.fst).Nodup)
    (hs : l.Pairwise before) (hc : 0 < c) (hn : 0 < n) (hm : 0 < m)
    (hz : ∀ (i : ℕ) (hi : i < l.length),
      0 < Z (pre next w y s l i) l[i].1 l[i].2 (w l[i].1) (y l[i].1))
    (v : ℕ) (_hv : 1 ≤ v) (hl : v ≤ l.length) :
    ∑ i ∈ range v, logAt next Z w y s l i ≤
      (v:ℝ)*Real.log (c*m) + Real.log (n.choose v:ℝ) + Real.log ((n:ℝ)*2^160) := by
  have hnd : ((l.take v).map Prod.fst).Nodup :=
    hd.sublist ((List.take_sublist v l).map Prod.fst)
  have h := hg (l.take v) hnd hs.take y
  rw [List.length_take,min_eq_left hl,mul_assoc _ (n:ℝ)] at h
  obtain ⟨pos,eq⟩ := trace next Z w y s l hz v hl
  have len : v ≤ n := by
    have h' := card_le_univ (l.map Prod.fst).toFinset
    rw [List.toFinset_card_of_nodup hd,List.length_map,Fintype.card_fin] at h'
    exact hl.trans h'
  have ch : 0 < (n.choose v:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos len)
  have hpow : 0 < (c*m)^v := by positivity
  rw [eq]
  refine (Real.log_le_log pos h).trans_eq ?_
  rw [Real.log_mul (mul_pos hpow ch).ne' (by positivity),
    Real.log_mul hpow.ne' ch.ne',Real.log_pow]

end CST2.V17Trace
