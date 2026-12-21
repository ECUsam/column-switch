import HybridFreezePath

/-! The extractor observes only the prefix at registration. The two
logs may have different lengths, different future compression answers
and different future registrations. They need not even be clean for
the equality of the deterministic prefix reads. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridFreezePrefix
open HybridFreeze HybridFreezePath
open TreeFreeze (Address)
set_option maxHeartbeats 800000

variable {S B D : Type} {m n cut : ℕ} {L : Log S B D m} {R : Log S B D n}

structure Same (L : Log S B D m) (R : Log S B D n) (cut : ℕ) : Prop where
  left : cut ≤ m
  right : cut ≤ n
  top : L.top = R.top
  slot : L.slot = R.slot
  rows : ∀ i j, i.val < cut → i.val = j.val →
    L.frame i = R.frame j ∧ L.raw i = R.raw j ∧ output L i = output R j

theorem flip (p : Same L R cut) : Same R L cut := by
  refine ⟨p.right,p.left,p.top.symm,p.slot.symm,?_⟩
  intro j i lt eq
  obtain ⟨f,r,o⟩ := p.rows i j (eq ▸ lt) eq.symm
  exact ⟨f.symm,r.symm,o.symm⟩

def matchesAt (L : Log S B D m) (cut : ℕ) (r : Frame S) (d : D) : Finset (Fin m) :=
  univ.filter (fun i => i.val < cut ∧ L.frame i = r ∧ output L i = d)

theorem transfer (p : Same L R cut) {i : Fin m} {r : Frame S} {d : D}
    (h : i ∈ matchesAt L cut r d) :
    ∃ j ∈ matchesAt R cut r d, i.val = j.val ∧ L.raw i = R.raw j := by
  obtain ⟨lt,fr,o⟩ := (mem_filter.mp h).2
  let j : Fin n := ⟨i.val,lt_of_lt_of_le lt p.right⟩
  obtain ⟨f,t,e⟩ := p.rows i j lt rfl
  exact ⟨j,mem_filter.mpr ⟨mem_univ _,lt,f.symm.trans fr,e.symm.trans o⟩,rfl,t⟩

theorem lookup_same (p : Same L R cut) (r : Frame S) (d : D) :
    lookup L cut r d = lookup R cut r d := by
  let a := matchesAt L cut r d
  let b := matchesAt R cut r d
  change (if h : a.Nonempty then some (L.raw (a.min' h)) else none) =
         (if h : b.Nonempty then some (R.raw (b.min' h)) else none)
  by_cases ha : a.Nonempty
  · obtain ⟨j,hj,eq,raw⟩ := transfer p (min'_mem a ha)
    have hb : b.Nonempty := ⟨j,hj⟩
    obtain ⟨i,hi,eq',_⟩ := transfer (flip p) (min'_mem b hb)
    have t : b.min' hb = j := by
      refine le_antisymm (min'_le b _ hj) ?_
      change j.val ≤ (b.min' hb).val
      rw [← eq,eq']
      exact min'_le a _ hi
    rw [dite_eq_left ha,dite_eq_left hb,t,raw]
  · have hb : ¬ b.Nonempty := by
      rintro ⟨j,hj⟩
      obtain ⟨i,hi,_⟩ := transfer (flip p) hj
      exact ha ⟨i,hi⟩
    rw [dite_eq_right ha,dite_eq_right hb]

theorem chain_same (p : Same L R cut) (k : ℕ) :
    readChain L cut k = readChain R cut k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext z
    simp only [readChain,lookup_same p,ih]

theorem path_same (p : Same L R cut) (k : ℕ) (a : Address S)
    (d : D) (route : List Bool) :
    readPath L cut k a d route = readPath R cut k a d route := by
  induction route generalizing a d with
  | nil => simp only [readPath,lookup_same p,chain_same p]
  | cons x xs ih => simp only [readPath,lookup_same p,ih,p.slot]

theorem frozen_same (blocks : S → ℕ) (s : S) (root : D) (route : List Bool)
    (p : Same L R (L.birth s root)) (eq : L.birth s root = R.birth s root) :
    frozen L blocks s root route = frozen R blocks s root route := by
  simp only [frozen,← eq,lookup_same p,path_same p,p.top]

/-- An authenticated path in a clean completed execution can be
decoded from a separately supplied copy of the registration prefix. -/
theorem replay {blocks : S → ℕ} {s : S} {root : D} {route : List Bool} {bs : List B}
    (parse : Parsed L) (ok : Clean L) (auth : Auth L blocks s root route bs)
    (p : Same L R (L.birth s root)) (eq : L.birth s root = R.birth s root) :
    frozen R blocks s root route = some bs := by
  rw [← frozen_same blocks s root route p eq]
  exact freeze parse ok auth

end CST2.HybridFreezePrefix
