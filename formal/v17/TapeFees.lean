import FreshOrder
import FiveKeys

/-! The five conditional estimates in Appendix A are averages over
completions of a history. An adaptive oracle machine instead reveals
one stream at first use. Measurability of the next test lets us pass
from the former to the latter without averaging over the future log. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TapeFees
open ProductAverage Filtration DrawLaw Potential Charges FreshOrder

variable {Z B E Y : Type}

/-- The five legal coordinates, allowing an equivalence of alphabets. -/
inductive Read (Z B E Y : Type) : ℕ → (Tape Z B E → Y) → Prop where
  | seed (e : Z ≃ Y) : Read Z B E Y 0 (fun w => e w.1)
  | old (e : B ≃ Y) : Read Z B E Y 1 (fun w => e w.2.1)
  | first (e : E ≃ Y) : Read Z B E Y 2 (fun w => e w.2.2.1)
  | second (e : E ≃ Y) : Read Z B E Y 3 (fun w => e w.2.2.2.1)
  | last (e : E ≃ Y) : Read Z B E Y 4 (fun w => e w.2.2.2.2)

theorem rename [Fintype Z] [Fintype Y] (e : Z ≃ Y) (P : Y → Prop) :
    prob (fun z => P (e z)) = prob P := by
  have he : (univ.filter (fun z => P (e z))).image e = univ.filter P := by
    ext y
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
    · intro h
      refine mem_image.mpr ⟨e.symm y, mem_filter.mpr ⟨mem_univ _,?_⟩, e.apply_symm_apply y⟩
      simpa using (mem_filter.mp h).2
  rw [prob,prob,← he,card_image_of_injective _ e.injective,Fintype.card_congr e]

variable [Fintype Z] [Fintype B] [Fintype E] [Fintype Y]

theorem marginal_key [Nonempty B] [Nonempty E] {u : ℕ} {read : Tape Z B E → Y}
    (pos : Read Z B E Y u read) (P : Y → Prop) (x : Tape Z B E) :
    avg (hist Z B E u) (ind (fun w => P (read w))) x = prob P := by
  cases pos with
  | seed e => exact (avg0 (fun z => P (e z)) x).trans (rename e P)
  | old e => exact (avg1 (fun _ b => P (e b)) x).trans (rename e P)
  | first e => exact (avg2 (fun _ _ r => P (e r)) x).trans (rename e P)
  | second e => exact (avg3 (fun _ _ _ r => P (e r)) x).trans (rename e P)
  | last e => exact (avg4 (fun _ _ _ _ r => P (e r)) x).trans (rename e P)

/-- A test on the fresh stream is defined by all compatible completions
of the current prefix. No acceptance predicate is part of this test. -/
def possible (u : ℕ) (x : Tape Z B E) (read : Tape Z B E → Y)
    (event : Tape Z B E → Prop) (y : Y) : Prop :=
  ∃ w, (hist Z B E u).r x w ∧ read w = y ∧ event w

def Visible (u : ℕ) (read : Tape Z B E → Y) (event : Tape Z B E → Prop) : Prop :=
  ∀ w v, (hist Z B E u).r w v → read w = read v → event w → event v

theorem project [Nonempty B] [Nonempty E] {u : ℕ} {read : Tape Z B E → Y}
    (pos : Read Z B E Y u read) (x : Tape Z B E) {event : Tape Z B E → Prop}
    (vis : Visible u read event) :
    prob (possible u x read event) = avg (hist Z B E u) (ind event) x := by
  rw [← marginal_key pos _ x]
  have hs (w : Tape Z B E) (hw : w ∈ fiber (hist Z B E u) x) :
      possible u x read event (read w) ↔ event w := by
    have hx := mem_fiber.mp hw
    constructor
    · rintro ⟨v,hv,he,ha⟩
      exact vis v w ((hist Z B E u).trans' ((hist Z B E u).symm' hv) hx) he ha
    · exact fun ha => ⟨w,hx,rfl,ha⟩
  unfold avg
  congr 1
  exact sum_congr rfl fun w hw => by simp only [ind,hs w hw]

def eventAt (A : ℕ → Tape Z B E → Prop)
    (lock sample batch : Tape Z B E → Prop) (fold : ℕ → Tape Z B E → Prop) :
    ℕ → Tape Z B E → Prop
  | 0 => charged (hist Z B E) A 0 lock
  | 1 => charged (hist Z B E) A 1 (fun w => sample w ∨ batch w)
  | 2 => charged (hist Z B E) A 2 (fold 1)
  | 3 => charged (hist Z B E) A 3 (fold 2)
  | _ => fold 3

def cap (σ e Q : ℚ) (b : ℕ → ℚ) : ℕ → ℚ
  | 0 => σ + δ 1
  | 1 => e + 28 / Q + δ 2
  | 2 => b 1 + δ 3
  | 3 => b 2 + δ 4
  | _ => b 3

/-- Transfer each of the five estimates to the fresh-coordinate law. -/
theorem fresh [Nonempty B] [Nonempty E] {u : ℕ} {read : Tape Z B E → Y}
    (pos : Read Z B E Y u read) (x : Tape Z B E)
    {A : ℕ → Tape Z B E → Prop} {lock sample batch : Tape Z B E → Prop}
    {fold : ℕ → Tape Z B E → Prop} {σ e Q : ℚ} {b : ℕ → ℚ}
    (h : Five (hist Z B E) A lock sample batch fold σ e Q b)
    (live : V (hist Z B E) A δ u x < 1)
    (vis : Visible u read (eventAt A lock sample batch fold u)) :
    prob (possible u x read (eventAt A lock sample batch fold u)) ≤ cap σ e Q b u := by
  rw [project pos x vis]
  rcases h with ⟨hl,ho,h₁,h₂,h₃⟩
  cases pos with
  | seed _ => exact hl x live
  | old _ => exact ho x live
  | first _ => exact h₁ x live
  | second _ => exact h₂ x live
  | last _ => exact h₃ x live

omit [Fintype Y] in
/-- Each ordinary event in the actual switch depends only on the
visible prefix and its fresh draw. This includes the crossing tests. -/
theorem visible {V₀ I : Type} [Field E] [AddCommGroup V₀] [Module E V₀]
    [Fintype I] {m R n s u : ℕ}
    (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V₀) (S : Finset (V₀ × V₀))
    (d : BatchLaw.Data E (Fin R → E) I n s) (T : ℕ) (b : ℕ → ℚ)
    (r₁ : BatchLaw.Batch E I n s → FoldDraws.Rule (Fin R → E) E (b 1))
    (r₂ : BatchLaw.Batch E I n s × E → FoldDraws.Rule (Fin R → E) E (b 2))
    (r₃ : BatchLaw.Batch E I n s × E × E → FoldDraws.Rule (Fin R → E) E (b 3))
    {read : Tape (Fin R → E) (BatchLaw.Batch E I n s) E → Y}
    (pos : Read (Fin R → E) (BatchLaw.Batch E I n s) E Y u read) :
    Visible u read (eventAt (FoldDraws.events b r₁ r₂ r₃)
      (FiveKeys.lock e S) (BatchLaw.sample d T) (BatchLaw.cancel d)
      (FoldDraws.fold b r₁ r₂ r₃) u) := by
  intro w v hw he
  let A := FoldDraws.events b r₁ r₂ r₃
  let H := hist (Fin R → E) (BatchLaw.Batch E I n s) E
  cases pos with
  | seed f =>
    have hz : w.1 = v.1 := f.injective he
    have hv := Adaptive.adapted H A 1 (x := w) (y := v) hz
    dsimp only [H,A] at hv
    simp only [eventAt, charged, FiveKeys.lock, hz, hv, imp_self]
  | old f =>
    have hz : w.1 = v.1 := hw
    have hb : w.2.1 = v.2.1 := f.injective he
    have hv := Adaptive.adapted H A 2 (x := w) (y := v) (Prod.ext hz hb)
    dsimp only [H,A] at hv
    simp only [eventAt, charged, BatchLaw.sample, BatchLaw.cancel, hz, hb, hv, imp_self]
  | first f =>
    change (w.1,w.2.1) = (v.1,v.2.1) at hw
    obtain ⟨hz,hb⟩ := Prod.mk.inj hw
    have ht : w.2.2.1 = v.2.2.1 := f.injective he
    have hv := Adaptive.adapted H A 3 (x := w) (y := v) (Prod.ext hw ht)
    dsimp only [H,A] at hv
    simp only [eventAt, charged, FoldDraws.fold, hz, hb, ht, hv, imp_self]
  | second f =>
    change ((w.1,w.2.1),w.2.2.1) = ((v.1,v.2.1),v.2.2.1) at hw
    obtain ⟨hp,ht⟩ := Prod.mk.inj hw
    obtain ⟨hz,hb⟩ := Prod.mk.inj hp
    have hr : w.2.2.2.1 = v.2.2.2.1 := f.injective he
    have hv := Adaptive.adapted H A 4 (x := w) (y := v) (Prod.ext hw hr)
    dsimp only [H,A] at hv
    simp only [eventAt, charged, FoldDraws.fold, hz, hb, ht, hr, hv, imp_self]
  | last f =>
    change (((w.1,w.2.1),w.2.2.1),w.2.2.2.1) = (((v.1,v.2.1),v.2.2.1),v.2.2.2.1) at hw
    obtain ⟨hp,hr⟩ := Prod.mk.inj hw
    obtain ⟨hq,ht⟩ := Prod.mk.inj hp
    obtain ⟨hz,hb⟩ := Prod.mk.inj hq
    have heq : w = v := Prod.ext hz (Prod.ext hb (Prod.ext ht (Prod.ext hr (f.injective he))))
    rw [heq]
    exact id

/-- One local invoice. Different adaptive key types may use different
alphabets. The switch constructor below derives the probability field. -/
structure Fee (Y : Type) [Fintype Y] where
  test : Y → Prop
  amount : ℚ
  bound : prob test ≤ amount

/-- Produce a payable test from the frozen list and the three fold
rules. Prefixes above threshold have already been charged. -/
def switchFee {V₀ I : Type} [Field E] [AddCommGroup V₀] [Module E V₀]
    [Fintype I] {m R n s u L : ℕ} [NeZero n]
    (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V₀) (S : Finset (V₀ × V₀))
    (hL : S.card ≤ L) (hR : 1 ≤ R)
    (d : BatchLaw.Data E (Fin R → E) I n s) (T : ℕ) (b : ℕ → ℚ)
    (r₁ : BatchLaw.Batch E I n s → FoldDraws.Rule (Fin R → E) E (b 1))
    (r₂ : BatchLaw.Batch E I n s × E → FoldDraws.Rule (Fin R → E) E (b 2))
    (r₃ : BatchLaw.Batch E I n s × E × E → FoldDraws.Rule (Fin R → E) E (b 3))
    {read : Tape (Fin R → E) (BatchLaw.Batch E I n s) E → Y}
    (pos : Read (Fin R → E) (BatchLaw.Batch E I n s) E Y u read)
    (x : Tape (Fin R → E) (BatchLaw.Batch E I n s) E) : Fee Y := by
  let A := FoldDraws.events b r₁ r₂ r₃
  let live := V (hist _ _ _) A δ u x < 1
  let ev := eventAt A (FiveKeys.lock e S) (BatchLaw.sample d T) (BatchLaw.cancel d)
    (FoldDraws.fold b r₁ r₂ r₃) u
  let cost := cap (FiveKeys.sigma L m (Fintype.card E)) (FiveKeys.old T n s)
    (Fintype.card E) b u
  refine ⟨fun y => live ∧ possible u x read ev y, if live then cost else 0, ?_⟩
  by_cases hl : live
  · have h := FiveKeys.five e S hL hR d T b r₁ r₂ r₃
    have hv := visible e S d T b r₁ r₂ r₃ pos
    have hbound : prob (possible u x read ev) ≤ cost := fresh pos x h hl hv
    simpa only [hl,true_and,ite_true] using hbound
  · simp [hl,prob]

/-- A surviving path that fails locally makes the single-coordinate
test true, regardless of the suffix of the private completion. -/
theorem covers_switch {V₀ I : Type} [Field E] [AddCommGroup V₀] [Module E V₀]
    [Fintype I] {m R n s u L : ℕ} [NeZero n]
    (e : (Fin m → E) ≃ₗ[E] ReplyModel.Pair E V₀) (S : Finset (V₀ × V₀))
    (hL : S.card ≤ L) (hR : 1 ≤ R)
    (d : BatchLaw.Data E (Fin R → E) I n s) (T : ℕ) (b : ℕ → ℚ)
    (r₁ : BatchLaw.Batch E I n s → FoldDraws.Rule (Fin R → E) E (b 1))
    (r₂ : BatchLaw.Batch E I n s × E → FoldDraws.Rule (Fin R → E) E (b 2))
    (r₃ : BatchLaw.Batch E I n s × E × E → FoldDraws.Rule (Fin R → E) E (b 3))
    {read : Tape (Fin R → E) (BatchLaw.Batch E I n s) E → Y}
    (pos : Read (Fin R → E) (BatchLaw.Batch E I n s) E Y u read)
    (x : Tape (Fin R → E) (BatchLaw.Batch E I n s) E)
    (w : Tape (Fin R → E) (BatchLaw.Batch E I n s) E)
    (prefixEq : (hist _ _ _ u).r x w)
    (live : V (hist _ _ _) (FoldDraws.events b r₁ r₂ r₃) δ u x < 1)
    (failed : eventAt (FoldDraws.events b r₁ r₂ r₃) (FiveKeys.lock e S)
      (BatchLaw.sample d T) (BatchLaw.cancel d) (FoldDraws.fold b r₁ r₂ r₃) u w) :
    (switchFee e S hL hR d T b r₁ r₂ r₃ pos x).test (read w) :=
  ⟨live,w,prefixEq,rfl,failed⟩

section AdaptiveKeys
variable {K H U : Type} [DecidableEq K] [Fintype K]
  {W : K → Type} [∀ k, Fintype (W k)] [∀ k, Nonempty (W k)]

/-- The account for the first attempt at each key. In the switch
case the invoice is switchFee. A private completion sees all other
streams, so each ancestor can be used consistently before it is read. -/
def account (M : Machine W H) (n : ℕ) (s : H)
    (bill : (k : K) → H → Others W k → Fee (W k)) (w : ∀ i, W i) : ℚ :=
  ∑ k ∈ keys M w n s, due M n s (fun j x o => (bill j x o).amount) w k

/-- Any family of accepting failures covered at first use is bounded by
the pathwise invoice budget in expectation. A different witness is
allowed on each opening. No independence of the opening choices is used. -/
theorem collect (M : Machine W H) (n : ℕ) (s : H)
    (bad : (∀ i, W i) → U → Prop)
    (bill : (k : K) → H → Others W k → Fee (W k))
    (cover : ∀ w a, bad w a → ∃ k x,
      first M k w n s = some x ∧ (bill k x (others k w)).test (w k))
    (budget : (∀ i, W i) → ℚ)
    (capPath : ∀ w, account M n s bill w ≤ budget w) :
    prob (fun w => ∃ a, bad w a) ≤
      ∑ w, (1/(Fintype.card (∀ i, W i) : ℚ)) * budget w := by
  refine (FreshOrder.charge M n s bad (fun k x o => (bill k x o).test)
    (fun k x o => (bill k x o).amount) cover
    (fun w k x _ => (bill k x (others k w)).bound)).trans ?_
  rw [sum_div]
  exact sum_le_sum fun w _ => by
    rw [one_div, mul_comm, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (capPath w) (Nat.cast_nonneg _)

omit [Fintype K] [∀ k, Nonempty (W k)] in
/-- A local ungated cap can be charged to the number of distinct keys,
even if a stream is read in pieces. -/
theorem rate_bound (M : Machine W H) (n : ℕ) (s : H)
    (bill : (k : K) → H → Others W k → Fee (W k))
    (β : ℚ) (w : ∀ i, W i)
    (bound : ∀ k x, first M k w n s = some x →
      (bill k x (others k w)).amount ≤ β) :
    account M n s bill w ≤ β * (keys M w n s).card := by
  calc
    _ ≤ ∑ _k ∈ keys M w n s, β := by
      apply sum_le_sum
      intro k hk
      obtain ⟨x,hx⟩ := (mem_keys M k w n s).mp hk
      simpa [due,hx] using bound k x hx
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
end AdaptiveKeys

end CST2.TapeFees
#print axioms CST2.TapeFees.rename
#print axioms CST2.TapeFees.marginal_key
#print axioms CST2.TapeFees.project
#print axioms CST2.TapeFees.fresh
#print axioms CST2.TapeFees.visible
#print axioms CST2.TapeFees.covers_switch
#print axioms CST2.TapeFees.collect
#print axioms CST2.TapeFees.rate_bound
