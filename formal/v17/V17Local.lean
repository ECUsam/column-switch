import V17KLSlice

/-! A single update for every possible witness of the displayed
cardinality. A finite mixture has exactly the recorded hit frequency,
so the slice estimate and the KL split apply before selecting a prior.
The empty witness family needs no feasibility assumption. -/
open Finset Real
open scoped Classical
noncomputable section
namespace CST2.V17Local
open V17Core V17Slice
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000

def score (A r L p z : ℝ) := (A*L-p*z)/r + p*log p-p

theorem convert_bound {A r L p z d D : ℝ} (hr : 0 < r)
    (h₁ : A * L ≤ p * (r*d + z)) (h₂ : p*d + p*log p - p ≤ D) :
    score A r L p z ≤ D := by
  have h : (A*L-p*z)/r ≤ p*d := (div_le_iff₀ hr).mpr (by linarith)
  unfold score
  linarith

theorem reverse_bound {A r L p z d ε : ℝ} (hr : 0 < r)
    (h : score A r L p z ≤ d + ε) :
    A * L ≤ p * (z - r * log p) + r * (p + d + ε) := by
  have h₁ : (A*L-p*z)/r ≤ d + ε + p - p*log p := by unfold score at h; linarith
  linarith [(div_le_iff₀ hr).mp h₁]

theorem mean_score {W : Type} [Fintype W] (a z : W → ℝ) (h : ∑ w, a w = 1)
    (A r L p t : ℝ) :
    ∑ w, a w * score (A - r * z w) r L p t =
      score (A - r * ∑ w, a w * z w) r L p t := by
  have id (x : ℝ) : score (A-r*x) r L p t = score A r L p t + (-(r*L/r)) * x := by
    unfold score
    ring
  simp only [id]
  exact affine a h z _ _

variable {X B Y : Type} [Fintype X] [Fintype B] [Fintype Y]
    {e : V16Lists.Cost} {q : ℕ} (M : Model X B Y e q)
    (v : Prior X) (b : B) (y : Y) (j : Fin e.m)

def prob (j : Fin e.m) := ((j.val:ℝ)+1)/e.m

abbrev Family := {R : Finset X // M.ok R ∧ (R.filter (M.hit b y)).card = j.val+1}

def reward (R : Finset X) := score
  ((e.s:ℝ) * (prob j - e.b/(e.m:ℝ)) - ((e.s:ℝ)+1) * M.fee b R)
  ((e.s:ℝ)+1) (log q) (prob j) (log (M.Z b y v.val))

theorem local_mix (a : Family M b y j → ℝ) (ha : ∀ w, 0 ≤ a w) (hs : ∑ w, a w = 1) :
    0 < M.Z b y v.val ∧
    ∑ w, a w * reward M v b y j w.val ≤
      V17KL.KL (V17KL.mix (fun w => uniform w.val) a) v.val := by
  let R : Family M b y j → Finset X := Subtype.val
  let P := fun w => uniform (R w)
  let u := V17KL.mix P a
  have hm : 0 < e.m := Nat.zero_lt_of_lt j.isLt
  have hR (w) : (R w).card = e.m := M.card _ w.property.1
  have hp : 0 < prob j := by unfold prob; positivity
  have hit : (∑ x, if M.hit b y x then u x else 0) = prob j := by
    unfold u P
    rw [counts]
    have he (w : Family M b y j) : ((R w).filter (M.hit b y)).card = j.val+1 :=
      w.property.2
    simp only [he,hR,Nat.cast_add,Nat.cast_one,← sum_mul,hs,one_mul,prob]
  have condlaw := slice (ok:=M.ok) (M.fee b) R (fun w => w.property.1) a ha hs hp hit
  obtain ⟨hpos,hstep⟩ := M.step v b y _ _ _ condlaw
  have htot : ∑ x, u x = 1 :=
    V17KL.total P (fun w => mass (R w) ((hR w).symm ▸ hm)) a hs
  have sep := V17KL.split u v.val (M.hit b y) (prob j)
    (mix_nonneg R a ha) htot v.pos v.total hp hit
  refine ⟨hpos,?_⟩
  unfold reward
  rw [mean_score a (fun w => M.fee b w.val) hs]
  exact convert_bound (by positivity) hstep sep

theorem update (ε : ℝ) (he : 0 < ε) :
    let p := ((j.val:ℝ)+1)/e.m
    ∃ v' : Prior X, ∀ R, M.ok R → (R.filter (M.hit b y)).card = j.val+1 →
      0 < M.Z b y v.val ∧
      ((e.s:ℝ)*(p-e.b/(e.m:ℝ)) - ((e.s:ℝ)+1)*M.fee b R)*log q ≤
        p*(log (M.Z b y v.val) - ((e.s:ℝ)+1)*log p) +
        ((e.s:ℝ)+1)*(p + (∑ x ∈ R, log (v'.val x / v.val x))/(e.m:ℝ) + ε) := by
  let P := fun w : Family M b y j => uniform w.val
  have hm : 0 < e.m := Nat.zero_lt_of_lt j.isLt
  have total (w : Family M b y j) : ∑ x, P w x = 1 :=
    mass _ (by rw [M.card _ w.property.1]; exact hm)
  obtain ⟨r,hr,ht,h⟩ := V17KL.update P v.val (fun w => reward M v b y j w.val)
    (fun w => positive _) total v.pos v.total
    (fun a ha hs => (local_mix M v b y j a ha hs).2) ε he
  refine ⟨⟨r,hr,ht⟩,?_⟩
  intro R hR hx
  let w : Family M b y j := ⟨R,hR,hx⟩
  have hz := local_mix M v b y j (fun z => if z = w then 1 else 0)
    (fun z => by split <;> norm_num) (by simp)
  refine ⟨hz.1,?_⟩
  have hh := h w
  change reward M v b y j R ≤ (∑ x, uniform R x * log (r x / v.val x)) + ε at hh
  rw [expectation R (fun x => log (r x / v.val x)),M.card _ hR] at hh
  exact reverse_bound (by positivity) hh

end CST2.V17Local
