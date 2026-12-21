import V16SwitchNext
import V16SwitchMenu

/-! Concrete Hybrid sheets from the existing verifier block. The
constant replies complete a single observed path. At an earlier key
only the exceptional sets enter the potential, and these are independent
of every reply. At a fold key its observed polynomial has already been
fixed. Agreement with a shared stream on *all* answers to its key
is still required by Reads, separately from this construction. -/
open scoped Classical
noncomputable section
namespace CST2.V16Switch
open DualTurn HybridLocal GatePath GateReceipt FreshOrder
open WorkNumbers (Stage)
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

variable {E Y : Type} [Field E] [Fintype E]
    {N n i k m Z : ℕ} {a : ReverseBatch.State E Y N} {o d : Stage}

def realize (b : Block a n i k m) (r : Row o d Z)
    (message : m = o.k) (oldRows : N = o.n) (samples : 28+i = o.s) (rows : n = d.n)
    (hd : b.setup Z) (hl : Listed b d) (ok : b.checked) : Sheet b o d Z where
  row := r
  message := message
  oldRows := oldRows
  samples := samples
  rows := rows
  first := table₁ b hd hl
  second := table₂ b hd hl
  third := table₃ b hd hl
  e₂ := dual b.fg.join
  e₃ := dual b.gj.join
  q₁ _ _ := b.f.q
  q₂ _ _ := b.g.q
  q₃ _ _ := b.j.q
  draw₁ := at₁ b hd hl rfl
  draw₂ := at₂ b hd hl ok rfl
  draw₃ := at₃ b hd hl ok rfl
  claim := claim₁ b hd hl

variable {src : ReverseBatch.State E Y 65536} (z : Switches src)
    (hd : z.setup) (hl : Listed z.first middle ∧ Listed z.second last) (ok : z.checked)

def front : Sheet z.first (HybridLocal.first .hybrid) middle 2283 :=
  realize z.first .first rfl rfl rfl rfl hd.1 hl.1 ok.1

def back : Sheet z.second middle last 293 :=
  realize z.second .second rfl rfl rfl rfl hd.2 hl.2 ok.2

include hd hl ok in
theorem built : Nonempty (Sheet z.first (HybridLocal.first .hybrid) middle 2283 ×
    Sheet z.second middle last 293) :=
  ⟨front z hd hl ok,back z hd hl ok⟩

variable {J P S : Type} [DecidableEq J] {W : J → Type} [∀ j, Fintype (W j)]
    {p : ℕ} {D : Codec P W} (M : Machine W S) (s : S) (idx : V16Index.Index D p)
    (t : ℕ) (w : ∀ j, W j)

theorem concrete (hq : Fintype.card E = p^6)
    (r₁ : Reads M s idx t w (front z hd hl ok)) (r₂ : Reads M s idx t w (back z hd hl ok))
    (bad : PathEvents.hit z.events) : ∃ i, V16Menu.fired M s (V16Index.menu idx) t w i :=
  fired M s idx t w hq r₁ r₂ ok bad

end CST2.V16Switch
#print axioms CST2.V16Switch.built
#print axioms CST2.V16Switch.concrete
