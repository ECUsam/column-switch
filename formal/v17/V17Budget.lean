import V17Index
import V16ListWords

/-! The six events on the two physical mother codes. The sum uses
the sharper projected-load term once per tail. -/
open scoped Classical
noncomputable section
namespace CST2.V17Budget
open V16Lists V16Tail ProductAverage V16Rank
set_option maxHeartbeats 2600000
set_option maxRecDepth 9000

def Line (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ (a : Sheet) [NeZero a.n], Ready a → a.p.b = 6 → 0 < a.k → 0 < a.p.u → 0 < a.p.m →
    ∀ x : Fin a.n → F, Function.Injective x →
      prob (fun w : Tape F a.n a.d => ¬ lines a (matrix a.k x w)) ≤ 1/2^160

def Rem (F : Type) [Field F] [Fintype F] : Prop :=
  ∀ (a : Sheet) [NeZero a.n], Ready a → a.p.b = 6 → 0 < a.k → 0 < a.p.u → 0 < a.p.m →
    ∀ x : Fin a.n → F, Function.Injective x →
      prob (fun w : Tape F a.n a.d => ¬ remainder a (matrix a.k x w) (project x w)) ≤ 1/2^160

variable {F : Type} [Field F] [Fintype F]

theorem one_tail (line : Line F) (rem : Rem F) (a : Sheet) [NeZero a.n]
    (ok : Ready a) (six : a.p.b = 6) (hk : 0 < a.k) (hu : 0 < a.p.u) (hm : 0 < a.p.m)
    (x : Fin a.n → F) (hx : Function.Injective x) :
    V16ListCost.residual a x ≤ 1/2^164 + (1/2^160 + 1/2^160) :=
  add_le_add (V17Index.projected ok x hx)
    (add_le_add (line a ok six hk hu hm x hx) (rem a ok six hk hu hm x hx))

variable {p : ℕ} [CharP F p] (hp : p = 2013265921 ∨ p = 2130706433)

include hp

theorem sharp (line : Line F) (rem : Rem F) :
    V16ListWords.cost F p ≤ 33/2^163 := by
  let _ : NeZero one.n := ⟨by decide +kernel⟩
  let _ : NeZero two.n := ⟨by decide +kernel⟩
  have h₁ := one_tail line rem one first rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (points F p 2 32768) (injective hp rfl)
  have h₂ := one_tail line rem two second rfl (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (points F p 8 8192) (injective hp rfl)
  exact (add_le_add h₁ h₂).trans (by decide +kernel)

theorem cost (line : Line F) (rem : Rem F) : V16ListWords.cost F p ≤ 13/2^160 :=
  (sharp hp line rem).trans (by decide +kernel)

end CST2.V17Budget
