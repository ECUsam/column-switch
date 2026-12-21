import V16Index
import V16Switch
import IssueTurnKeys

/-! Every first-use description must agree with a whole one-key test,
including off-path values. Charges are checked here for both switches. -/
open scoped Classical
noncomputable section
namespace CST2.V16Switch
open GatePath GateReceipt FreshOrder DrawLaw DualTurn
open WorkNumbers (Stage)
set_option maxHeartbeats 850000
set_option maxRecDepth 12000

variable {J P S : Type} [DecidableEq J] {W : J → Type} [∀ j, Fintype (W j)]
    {p : ℕ} {D : Codec P W} (M : Machine W S) (s : S) (d : V16Index.Index D p)
    (t : ℕ) (w : ∀ j, W j)
    {E Y : Type} [Field E] [Fintype E] {N n i k m Z : ℕ}
    {a : ReverseBatch.State E Y N} {b : Block a n i k m} {o dest : Stage}

def Reads (h : Sheet b o dest Z) : Prop :=
  ∀ u : Fin 5, V16Index.At M s d t w (price p o u)
    (fee h u (IssueTurnKeys.position _ _ _ u)) (IssueTurnKeys.read _ _ _ u b.tape)

theorem use_key (hq : Fintype.card E = p^6) {h : Sheet b o dest Z}
    (r : Reads M s d t w h) (bad : Hit h) :
    ∃ i, V16Menu.fired M s (V16Index.menu d) t w i := by
  obtain ⟨u,hu⟩ := bad
  have pos := IssueTurnKeys.position (Fin 34 → E) (BatchDraw E N i) E u
  exact V16Index.charge M s d t w (r u) (fee_le h d.prime hq u pos) (hu pos)

variable {src : ReverseBatch.State E Y 65536} {z : Switches src}
    {h₁ : Sheet z.first (HybridLocal.first .hybrid) HybridLocal.middle 2283}
    {h₂ : Sheet z.second HybridLocal.middle HybridLocal.last 293}

theorem fired (hq : Fintype.card E = p^6) (r₁ : Reads M s d t w h₁)
    (r₂ : Reads M s d t w h₂) (ok : z.checked) (bad : PathEvents.hit z.events) :
    ∃ i, V16Menu.fired M s (V16Index.menu d) t w i :=
  (both h₁ h₂ d.prime hq ok bad).elim
    (use_key M s d t w hq r₁) (use_key M s d t w hq r₂)

end CST2.V16Switch
#print axioms CST2.V16Switch.use_key
#print axioms CST2.V16Switch.fired
