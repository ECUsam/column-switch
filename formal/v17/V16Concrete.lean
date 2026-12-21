import V16Loss
import V16SwitchBuild
import V16ListWords

/-! Use the canonical two switches. A key binding for these switches
requires neither a supplied fold table nor a caller-selected reply
function. A separate lemma converts the generated code's simultaneous
list property to the two masked list properties used here. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V16Concrete
open V16Theorem V16Hybrid V16RankComplete V16TailDigits
open DualRegister DualDocket V16Binding V16Parse V16Index
open HybridExperiment HybridOnline HybridTargetsFrame
open ProductAverage OnlineLoss
set_option maxRecDepth 26000
set_option maxHeartbeats 7500000
set_option genSizeOf false
set_option genInjectivity false

variable {J P S : Type} [DecidableEq J] [Fintype J]
    {Y : J → Type} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    {p t : ℕ} (M : FreshOrder.Machine Y S) (s : S) {D : GatePath.Codec P Y}
    (d : Index D p)
    {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p]

section Occurrence
variable (w : ∀ j, Y j) {c : Config Spec F K p}
    {j : DualJournal.Journal Spec} {h : Streams K} {u : Commit K}
    (o : DualPacket.Item c j h u)

def lists := V16Switch.Listed o.turns.first HybridLocal.middle ∧
    V16Switch.Listed o.turns.second HybridLocal.last

def linked : Prop :=
  Ends M s d t w o ∧
    ∀ (hd : o.turns.setup) (hl : lists o) (ok : o.turns.checked),
      V16Switch.Reads M s d t w (V16Switch.front o.turns hd hl ok) ∧
      V16Switch.Reads M s d t w (V16Switch.back o.turns hd hl ok)

omit [Fintype J] [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)] in
theorem bind_one (r : linked (t:=t) M s d w o) (hd : o.turns.setup) (hl : lists o)
    (ok : o.turns.checked) : Bound M s d t w o :=
  ⟨r.1,_,_,r.2 hd hl ok⟩

end Occurrence

section Docket
variable {Ω X : Type} [Fintype Ω] (E : Ω ≃ (∀ j, Y j)) (l : Logs Spec Ω)
    (c : Config Spec F K p) (b : Blocks Ω) (a : Messages F K Ω t)

def excluded (w : Ω) := timeout c b w ∨ V16ListWords.exception c.prime (digits c) b w

def connections : Prop :=
  ∀ w, ¬ excluded c b w → ¬ (out l (decode c b a) w).code → Ready l.iv (l.logs w) →
    ∀ e ∈ (out l (decode c b a) w).batch.entries, DualPacket.Checks e.item →
      linked (t:=t) M s d (E w) e.item

def listed : Prop :=
  ∀ w, ¬ excluded c b w → ¬ (out l (decode c b a) w).code →
    ∀ e ∈ (out l (decode c b a) w).batch.entries, lists e.item

theorem assemble (v : View Spec X (gates M s d E l (decode c b a)))
    (same : ∀ w, journal l w = DualJournal.capture v w)
    (ready : ∀ w, Ready l.iv (l.logs w) → Ready v.iv (v.logs w))
    (h : connections M s d E l c b a) (cert : listed l c b a) :
    wires M s d E l (decode c b a) (excluded c b) := by
  intro w no hc ok e he chk
  apply bind_one M s d (E w) e.item (h w no hc ok e he chk)
    (code_clear _ hc e he) (cert w no hc e he)
  have loaded := parsed (journal l w) (decode c b a w) e he
  have aux (j : DualJournal.Journal Spec) (heq : j = DualJournal.capture v w)
      {g : Streams K} {u : Commit K} (o : DualPacket.Item c j g u)
      (hl : DualPacket.Loaded o) (ci : DualPacket.Checks o) : o.turns.checked := by
    subst j
    have auth := (DualRecover.authenticated v w o (replay v w (ready w ok)).1 hl ci).1
    exact ⟨auth.1.1,auth.2.1⟩
  exact aux _ (same w) e.item loaded chk

end Docket

end CST2.V16Concrete
