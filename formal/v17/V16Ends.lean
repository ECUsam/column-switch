import V16Head
import V16Index
import DualEndRates
import DualPacket

/-! Bind the two head reads, one terminal sample and eight quadratic
reads to the actual stream coordinates. A declaration after a draw
cannot change the stored test for that coordinate. -/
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

structure Ends : Prop where
  anchor : At M s d t w (HybridLocal.beta p .hybrid) (V16Head.pair c j u)
    (h.anchor u.root)
  project : At M s d t w (HybridLocal.beta p .hybrid) (V16Head.project c j u h a.reply)
    a.reply.w
  sample : At M s d t w (WorkNumbers.sampling HybridLocal.last)
    (DualEndRates.sample a.turns.port a.final.x) a.final.d
  rounds : ∀ f ∈ DualEndRates.charges a.final,
    At M s d t w (HybridLocal.beta p .hybrid) f.1 f.2

theorem head (r : Ends M s d t w a) (fail : a.reply.bad (2^40)) :
    ∃ i, V16Menu.fired M s (menu d) t w i := by
  rcases V16Head.covers c j u h a.reply fail with l|l
  · exact charge M s d t w r.anchor le_rfl l
  · exact charge M s d t w r.project le_rfl l

theorem terminal (r : Ends M s d t w a) (ok : Checks a) (fail : DualEnd.bad a.final) :
    ∃ i, V16Menu.fired M s (menu d) t w i := by
  have hit := (DualEnd.all a.final).mpr fail
  obtain ⟨_,_,_,prices,matching⟩ := DualEndRates.certified a.final .hybrid c.extension ok.close
  rw [matching, PathEvents.cons] at hit
  rcases hit with l|⟨e,he,yes⟩
  · exact charge M s d t w r.sample le_rfl l
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
    exact charge M s d t w (r.rounds f hf) (prices f hf) yes

end CST2.V16Binding
