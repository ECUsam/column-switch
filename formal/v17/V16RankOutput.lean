import V16RankSetup
import V16Parse

/-! The setup event of the parsed docket. The setup bound is paid once
for the whole list, including when the list is chosen after seeing both
tables. No independence condition on messages or journal is needed. -/
open scoped Classical
noncomputable section
namespace CST2.V16RankOutput
open DualRegister DualJournal V16Parse V16RankTapes ProductAverage
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
  [Algebra F K] {p t : ℕ} [CharP F p] {c : Config Spec F K p}
  {Ω : Type} [Fintype Ω] [Nonempty Ω]
  (j : Ω → Journal Spec) (x : Ω → Input c t) (s : Setup Ω F)
  (h₁ : ∀ w, (x w).d₁ = row₁ K p s w)
  (h₂ : ∀ w, (x w).d₂ = row₂ K p s w)

include h₁ h₂ in
theorem sharp : prob (fun w => (output (j w) (x w)).code) ≤ 1/2^255 := by
  apply V16RankSetup.sharp K c.prime c.size s
  intro w bad
  have no := V16Parse.code (j w) (x w) bad
  rw [h₁ w,h₂ w] at no
  exact no

include h₁ h₂ in
theorem certified : prob (fun w => (output (j w) (x w)).code) ≤ 14/2^160 :=
  (sharp j x s h₁ h₂).trans (by decide +kernel)

/-- Construct the parser input without accepting arbitrary code matrices. -/
def input (c : Config Spec F K p) (s : Setup Ω F)
    (h : Ω → Streams K) (entries : Ω → List (Wire F K t))
    (extras : Ω → Fin t → List Prop) (w : Ω) : Input c t where
  d₁ := row₁ K p s w
  d₂ := row₂ K p s w
  coords₂ := bits 11
  h := h w
  entries := entries w
  extras := extras w

theorem generated (c : Config Spec F K p) (s : Setup Ω F)
    (h : Ω → Streams K) (entries : Ω → List (Wire F K t))
    (extras : Ω → Fin t → List Prop) :
    prob (fun w => (output (j w) (input c s h entries extras w)).code) ≤ 1/2^255 :=
  sharp j _ s (fun _ => rfl) (fun _ => rfl)

end CST2.V16RankOutput
