import V16Menu
import V16Read

/-! Build the ledger from test descriptions, with no bound on the
descriptions supplied by the caller. A description contributes only
when it fits its tariff. An occurrence of a real protocol test proves
that this guard is open by a uniform split of the answer alphabet. -/
open scoped Classical
noncomputable section
namespace CST2.V16Index
open V16Menu GatePath GateReceipt FreshOrder TapeFees ProductAverage
set_option maxRecDepth 10000
set_option maxHeartbeats 3500000

variable {J P S : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
  {p : ℕ} (M : Machine Y S) (s : S) (D : Codec P Y)

structure Index (p : ℕ) where
  prime : p = 2013265921 ∨ p = 2130706433
  rates : ∀ a, D.rate a ∈ HybridLocal.etas p .hybrid
  test : ∀ k, Others Y k → Y k → Prop

variable {D} (d : Index D p)

include d in
omit [DecidableEq J] [∀ j, Fintype (Y j)] in
theorem positive (a : P) : 0 ≤ (D.rate a).1 := by
  have h := d.rates a
  have hp := d.prime
  rcases hp with rfl|rfl <;>
    simp only [HybridLocal.etas, List.mem_cons, List.not_mem_nil, or_false] at h <;>
    rcases h with h|h|h <;> rw [h] <;> decide +kernel

include d in
omit [DecidableEq J] [∀ j, Fintype (Y j)] in
theorem nonneg (k : J) : 0 ≤ cap D p k := by
  have b := (HybridLocal.bounds p .hybrid d.prime).2.1
  unfold V16Menu.cap
  split
  · exact positive d _
  · exact b

def choose (k : J) (r : Others Y k) : {f : Fee (Y k) // f.amount ≤ cap D p k} :=
  if h : prob (d.test k r) ≤ cap D p k then
    ⟨⟨d.test k r, cap D p k, h⟩,le_rfl⟩
  else ⟨V16Read.empty _,nonneg d k⟩

def menu : Menu D p where
  rate a := ⟨d.rates a,positive d a⟩
  select := choose d

variable (t : ℕ) (w : ∀ j, Y j) {A : Type} [Fintype A]

/-- The full test agrees on every completion of the key, with a
possibly unused uniform suffix. The tariff is identified by the key
kind and by its stage. No probability of an opening is an input. -/
def At (q : ℚ) (f : Fee A) (x : A) : Prop :=
  ∃ k, available M s (D:=D) t w k ∧ cap D p k = q ∧
    ∃ n : ℕ, 0 < n ∧ ∃ e : Y k ≃ A × Fin n,
      (e (w k)).1 = x ∧ d.test k (others k w) = fun y => f.test (e y).1

theorem reads {q : ℚ} {f : Fee A} {x : A}
    (h : At M s d t w q f x) (cost : f.amount ≤ q) :
    Reads M s (menu d) t w f x := by
  obtain ⟨k,ha,hq,n,hn,e,hx,ht⟩ := h
  let _ : NeZero n := ⟨hn.ne'⟩
  have low : prob (d.test k (others k w)) ≤ cap D p k := by
    rw [ht, V16Read.uniform e f.test, hq]
    exact f.bound.trans cost
  refine ⟨k,ha,fun y => (e y).1,hx,?_⟩
  simp only [menu,choose,dite_eq_left low]
  exact ht

theorem charge {q : ℚ} {f : Fee A} {x : A}
    (h : At M s d t w q f x) (cost : f.amount ≤ q) (bad : f.test x) :
    ∃ i, fired M s (menu d) t w i :=
  used M s _ t w (reads M s d t w h cost) bad

end CST2.V16Index
