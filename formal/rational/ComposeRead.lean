import ComposeSum
import DrawFee

/-!
Local test interface for a single address fibre. Each eligible continuation
at that address uses the same stage. In particular a multiplier fibre must
supply the support data BEFORE the fresh coordinates and a bijection onto
independent power draws and residual coins. No probability bound for this
case is an input. Other stages expose their separate local estimates.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Compose
open Numeric

variable {I O C X M Y : Type} [DecidableEq I]

def stageRate (koala lite compact : Bool) : Stage → ℚ
  | .anchor => anc (prime koala) (len lite) (threshold lite) (listCap lite)
  | .projection => proj (prime koala) (len lite) (threshold lite) (listCap lite)
  | .link => link (prime koala) (degree compact)
  | .first _ | .last _ => 2 / (prime koala)^6
  | _ => 0

theorem stageRate_le (k l c : Bool) (d : Stage) : stageRate k l c d ≤ betaBound := by
  have h := localFees k l c
  simp only [max_le_iff] at h
  have hz := (fees k l c).2.1
  cases d with
  | anchor => exact h.1.1
  | projection => exact h.1.2
  | link => exact h.2.2.1
  | first | last => exact h.2.2.2
  | _ => exact hz

theorem History.tests_lower (h : History I) (i : I) {η : Bool → ℚ}
    (he : ∀ b, 0 ≤ η b) (β : ℚ) :
    History.onRead h.keys (fun _ => β) i ≤ h.tests β η i := by
  have hx : 0 ≤ ξ η := (he false).trans (le_max_left _ _)
  unfold tests
  refine le_trans (le_trans (le_add_of_nonneg_right ?_)
    (le_add_of_nonneg_right ?_)) (le_add_of_nonneg_right ?_)
  · unfold onRead
    split
    · exact he _
    · exact le_rfl
  · unfold onRead
    split <;> first | exact hx | exact le_rfl
  · unfold onRead prediction
    split_ifs <;> first | exact hx | exact le_rfl

theorem History.tests_mono (h : History I) (i : I) (η : Bool → ℚ) {β γ : ℚ}
    (hβ : β ≤ γ) : h.tests β η i ≤ h.tests γ η i := by
  unfold tests
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  unfold onRead
  split <;> first | exact hβ | exact le_rfl

def fixed (r : Y → Trace I O C X M) (i : I) (s : Stage) : Prop :=
  ∀ a o d, (r a).key o d = i → (r a).tested o d → d = s

abbrev Draws (F : Type) (c : Bool) := Good.Draw F (degree c + 1)

/-- A multiplier address can have extra coins. For each fixed residual
label the same support map is used for every draw and every continuation.
The reply realizing the registered support is allowed to depend on both. -/
structure Selection (k c : Bool) (r : Y → Trace I O C X M) (i : I)
    (F Z Reply : Type) [Field F] [Fintype F] where
  fieldSize : (Fintype.card F : ℚ) = prime k
  repr : Y ≃ Z × Draws F c
  support : Z → Draws F c → Reply → Finset (Fin (points c))
  common : Z → Finset (Fin (points c)) → Prop
  geometry : ∀ z, Good.Geometry (1024 + degree c) (degree c + 1)
    (1024 + 3 * degree c) 96 (support z) (common z)
  realize : ∀ z ω o, let p := r (repr.symm (z, ω))
    p.key o .multiplier = i → p.tested o .multiplier →
      ∃ g, (support z ω g).card = (p.firstSupport o).card ∧
        (common z (support z ω g) → p.represented o)

variable [Fintype Y] {k l c : Bool} {r : Y → Trace I O C X M} {i : I}

omit [DecidableEq I] in
theorem Selection.total {F Z Reply : Type} [Field F] [Fintype F] [Fintype Z]
    (s : Selection k c r i F Z Reply) (one : fixed r i .multiplier)
    (thresholds : ∀ a, (r a).A = 1024 + 3 * degree c) :
    (∑ a, flag ((r a).fault i)) ≤ (Fintype.card Y : ℚ) * betaBound := by
  rw [← Equiv.sum_comp s.repr.symm (fun a => flag ((r a).fault i)),
    Fintype.sum_prod_type, Fintype.card_congr s.repr, Fintype.card_prod,
    Nat.cast_mul, mul_assoc, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun z _ => ?_
  apply drawFee k c s.fieldSize (s.geometry z) (fun ω => (r (s.repr.symm (z, ω))).fault i)
  rintro ω ⟨o, d, hd, ht, bad⟩
  have hd' := one _ o d hd ht
  subst d
  obtain ⟨g, size, good⟩ := s.realize z ω o hd ht
  change (r _).A ≤ _ ∧ ¬ (r _).represented o at bad
  refine ⟨g, ?_, fun h => bad.2 (good h)⟩
  rw [size, ← thresholds (s.repr.symm (z, ω))]
  exact bad.1

/-- Classify the fresh read before summing any charges. An idle read has
no tested failure. An ordinary read pays only its stage rate. Gate tests
can spend only their own post-gate tickets. -/
inductive ReadLaw (k l c : Bool) (r : Y → Trace I O C X M) (h : Y → History I)
    (i : I) : Prop
  | idle (safe : ∀ a, ¬ (r a).fault i)
  | ordinary (d : Stage) (tag : d ≠ .multiplier ∧ d ≠ .head ∧ d ≠ .tail)
      (one : fixed r i d) (reached : ∀ a, i ∈ (h a).keys)
      (localRate : (∑ a, flag ((r a).fault i)) ≤ (Fintype.card Y : ℚ) * stageRate k l c d)
  | gated (tail : Bool) (one : fixed r i (if tail then .tail else .head))
      (paid : (∑ a, flag ((r a).fault i)) ≤
        ∑ a, (h a).tests 0 (eta k l c) i)
  | selection {F Z Reply : Type} [Field F] [Fintype F] [Fintype Z]
      (one : fixed r i .multiplier) (reached : ∀ a, i ∈ (h a).keys)
      (data : Selection k c r i F Z Reply)

theorem ReadLaw.price {h : Y → History I} (law : ReadLaw k l c r h i)
    (thresholds : ∀ a, (r a).A = 1024 + 3 * degree c) :
    (∑ a, flag ((r a).fault i)) ≤ ∑ a, (h a).tests betaBound (eta k l c) i := by
  obtain ⟨he, hb, _⟩ := fees k l c
  have lower (reached : ∀ a, i ∈ (h a).keys) :
      (Fintype.card Y : ℚ) * betaBound ≤ ∑ a, (h a).tests betaBound (eta k l c) i := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun a _ => le_trans ?_ ((h a).tests_lower i he betaBound)
    simp only [History.onRead, ite_eq_left (reached a), le_refl]
  cases law with
  | idle safe =>
    refine sum_le_sum fun a _ => le_trans ?_ ((h a).tests_lower i he betaBound)
    simp only [flag, ite_eq_right (safe a), History.onRead]
    split <;> first | exact hb | exact le_rfl
  | ordinary d _ _ reached localRate =>
    exact localRate.trans ((mul_le_mul_of_nonneg_left (stageRate_le k l c d)
      (Nat.cast_nonneg _)).trans (lower reached))
  | gated _ _ paid =>
    exact paid.trans (sum_le_sum fun a _ => (h a).tests_mono i _ hb)
  | selection one reached data =>
    exact (data.total one thresholds).trans (lower reached)

end RationalSwitch.Compose

