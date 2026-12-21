import V16Ends
import V16SwitchMenu
import V16ParseView
import V16Transport
import DualBound

/-! Connect the actual 23 raw failures to 21 fresh-coordinate tests.
The ledger can also charge prefixes without an accepted opening. -/
open scoped Classical
noncomputable section
namespace CST2.V16Binding
open V16Index DualRegister DualJournal DualPacket
set_option maxRecDepth 24000
set_option maxHeartbeats 6200000
set_option genSizeOf false
set_option genInjectivity false

variable {J P S : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
    {p : ℕ} (M : FreshOrder.Machine Y S) (s : S) {D : GatePath.Codec P Y}
    (d : Index D p) (t : ℕ) (w : ∀ j, Y j)
    {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p] {c : Config Spec F K p}
    {j : Journal Spec} {h : Streams K} {u : Commit K} (a : Item c j h u)

def Bound : Prop :=
  Ends M s d t w a ∧
    ∃ h₁ : V16Switch.Sheet a.turns.first (HybridLocal.first .hybrid) HybridLocal.middle 2283,
    ∃ h₂ : V16Switch.Sheet a.turns.second HybridLocal.middle HybridLocal.last 293,
      V16Switch.Reads M s d t w h₁ ∧ V16Switch.Reads M s d t w h₂

theorem account (r : Bound M s d t w a) (ok : Checks a) (hs : a.turns.checked)
    (bad : PathEvents.hit a.fees) :
    ∃ i, V16Menu.fired M s (menu d) t w i := by
  obtain ⟨endpoints,h₁,h₂,r₁,r₂⟩ := r
  rcases (faults a).mp bad with l|l|l
  · exact head M s d t w a endpoints l
  · exact V16Switch.fired M s d t w c.extension r₁ r₂ hs l
  · exact terminal M s d t w a endpoints ok l

open DualDocket HybridExperiment V16Parse

variable {Ω X : Type} [Fintype Ω] [Fintype J] [∀ j, Nonempty (Y j)]
    (E : Ω ≃ (∀ j, Y j)) (z : Ω → Result c t)

def bill := V16Transport.audit E (V16Menu.audit M s (menu d) t (fun y => z (E.symm y)))

theorem charged (x : Ω) (i : Fin t) :
    (bill M s d t E z).gates.fail i x ↔ V16Menu.fired M s (menu d) t (E x) i :=
  V16Menu.record M s (menu d) t (E x) (fun y => z (E.symm y)) i

/-- The binding is an identity on local test functions, restricted to
items whose checks succeeded. It does not mention the recovered value. -/
def Bind (x : Ω) : Prop :=
  ∀ e ∈ (z x).batch.entries, Checks e.item → Bound M s d t (E x) e.item

variable (v : View Spec X (bill M s d t E z).gates)

theorem clear (x : Ω) (hj : (z x).journal = capture v x)
    (hp : (z x).parsed) (hc : ¬ (z x).code)
    (ok : HybridTargetsFrame.Ready v.iv (v.logs x)) (r : Bind M s d t E z x)
    (none : ∀ i, ¬ (bill M s d t E z).gates.fail i x) :
    ¬ (z x).bad := by
  have no : ∀ i, ¬ V16Menu.fired M s (menu d) t (E x) i :=
    fun i hi => none i ((charged M s d t E z x i).mpr hi)
  have step (o : Result c t) (he : o.journal = capture v x)
      (parsed : o.parsed) (code : ¬ o.code)
      (rr : ∀ e ∈ o.batch.entries, Checks e.item → Bound M s d t (E x) e.item) :
      ¬ o.bad := by
    rcases o with ⟨j',b⟩
    change j' = capture v x at he
    subst j'
    rintro ⟨e,he,check,bad⟩
    have ha := (DualRecover.authenticated v x e.item (replay v x ok).1
      (parsed e he) check).1
    apply bad
    apply DualRecover.ready v x e.item ok (parsed e he) check (code_clear b code e he)
    intro hit
    obtain ⟨i,hi⟩ := account M s d t (E x) e.item (rr e he check) check
      ⟨ha.1.1,ha.2.1⟩ hit
    exact no i hi
  exact step _ hj hp hc r

end CST2.V16Binding
