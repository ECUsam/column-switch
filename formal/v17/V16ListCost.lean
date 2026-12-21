import V16Lists
import V16RankSetup

/-! What remains of the strict-list setup charge. The three terms per
table below are probabilities of explicit finite events, not declarations
of tail bounds. The distance terms alone are paid unconditionally.
Neither independence between tails nor independence of these events
within a tail is used. -/
open scoped Classical
noncomputable section
namespace CST2.V16ListCost
open ProductAverage V16Tail V16Lists V16Rank V16RankTapes CodeRank
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

variable {F : Type} [Field F] [Fintype F]

def residual (a : Sheet) (x : Fin a.n → F) : ℚ :=
  prob (fun w : Tape F a.n a.d => ¬ projected a (project (k:=a.k) x w)) +
    (prob (fun w : Tape F a.n a.d => ¬ lines a (matrix a.k x w)) +
     prob (fun w : Tape F a.n a.d => ¬ remainder a (matrix a.k x w) (project x w)))

def tests (a : Sheet) (x : Fin a.n → F) (w : Tape F a.n a.d) : Prop :=
  projected a (project (k:=a.k) x w) ∧ lines a (matrix a.k x w) ∧
    remainder a (matrix a.k x w) (project x w)

theorem leftover (a : Sheet) [NeZero a.n] (x : Fin a.n → F) :
    prob (fun w => ¬ tests a x w) ≤ residual a x := by
  unfold residual
  apply StreamUnion.cover_three _ _ _ _ (Classical.arbitrary _)
  intro w hw
  by_cases hA : projected a (project (k:=a.k) x w)
  · by_cases hl : lines a (matrix a.k x w)
    · exact Or.inr (Or.inr fun h => hw ⟨hA,hl,h⟩)
    · exact Or.inr (Or.inl hl)
  · exact Or.inl hA

variable (K C : Type) [Field K] [Algebra F K] [Fintype K] [Fintype C]

def full (a : Sheet) (x : Fin a.n → F) (w : Tape F a.n a.d) : Prop :=
  CodeSimultaneous.bounds (matrix a.k x w) (C → K) a.p.Z a.p.T a.p.L

theorem charge {a : Sheet} [NeZero a.n] (ok : Ready a) (q : 2013265921^2 ≤ Fintype.card F)
    (x : Fin a.n → F) (hx : Function.Injective x) :
    prob (fun w => ¬ full K C a x w) ≤
      rate (Fintype.card F) a.k a.n a.d a.p.Z + residual a x := by
  refine V16Rank.combine (V16Tail.scalar x hx a.k a.d a.p.Z) (leftover a x) ?_
  intro w hw
  by_cases hz : scalarZeros (matrix a.k x w) a.p.Z
  · exact Or.inr fun h => hw (simultaneous K C ok q hz h.1 h.2.1 h.2.2)
  · exact Or.inl hz

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {p : ℕ} [CharP F p]

theorem combined (hp : p = 2013265921 ∨ p = 2130706433)
    (hq : Fintype.card F = p^2) (s : Setup Ω F) :
    prob (fun w => ¬(full K C one (points F p 2 32768) (s.first w) ∧
      full K C two (points F p 8 8192) (s.second w))) ≤
      1/2^255 + (residual one (points F p 2 32768) + residual two (points F p 8 8192)) := by
  have q : 2013265921^2 ≤ Fintype.card F := by
    rw [hq]
    rcases hp with rfl|rfl <;> decide +kernel
  let _ : NeZero one.n := ⟨by decide +kernel⟩
  let _ : NeZero two.n := ⟨by decide +kernel⟩
  have h₁ := charge K C first q (points F p 2 32768) (injective hp rfl)
  have h₂ := charge K C second q (points F p 8 8192) (injective hp rfl)
  rw [hq] at h₁ h₂
  obtain ⟨a,b⟩ := V16Zero.sharp hp
  have ca := h₁.trans (add_le_add a le_rfl)
  have cb := h₂.trans (add_le_add b le_rfl)
  refine le_trans (V16Rank.combine ((s.first_uniform _).trans_le ca)
    ((s.second_uniform _).trans_le cb) ?_) ?_
  · intro w hw
    by_cases h : full K C one (points F p 2 32768) (s.first w)
    · exact Or.inr fun t => hw ⟨h,t⟩
    · exact Or.inl h
  · rw [add_add_add_comm,show (1:ℚ)/2^256 + 1/2^256 = 1/2^255 by decide +kernel]

end CST2.V16ListCost
