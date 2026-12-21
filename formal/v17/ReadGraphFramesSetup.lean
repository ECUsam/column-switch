import ReadGraphFrames
import StreamBound

/-! Concrete setup request and prefix agreement. The first n+1 rate
blocks arrive in canonical squeeze order. A sampler may finish on a
partial final block. The graph parser gives the same result on every
subsequent functional extension, even if later calls add other paths. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ReadGraphFramesSetup
open PermLog PermPath FramedKey PadKey RawTrace PermProgram ReadGraphFrames
set_option maxHeartbeats 3600000
set_option maxRecDepth 9300

variable {W X Ω A : Type} {t m n b h : ℕ} {l : Label} {k : Key}
    (e : Block ≃ (Fin m → W)) {G H : Graph}

theorem visible {v : Fin b → Block} (prod : Produced l k 0 G v)
    (fit : b ≤ KeyWords.size l t k) (hk : h ≤ b*m) :
    SamplerRead.Seen (JointSelect.addr l t k) e G h
      (hk.trans (Nat.mul_le_mul_right m fit))
      (LimbCutoff.take hk (LimbRate.flatten b e v)) := by
  intro a
  let i : Fin b × Fin m := finProdFinEquiv.symm (Fin.castLE hk a)
  obtain ⟨z,tr,hz⟩ := prod i.1
  rw [Nat.zero_add] at tr
  exact ⟨z,tr,congrArg (fun x => e x i.2) hz⟩

theorem fit_of_log {v : Fin (n+1) → Block} (prod : Produced l k 0 G v)
    (bd : StreamBound.Bounded xorRate G) (cap : G.card ≤ t) :
    n+1 ≤ KeyWords.size l t k := by
  obtain ⟨z,tr,_⟩ := prod (Fin.last n)
  rw [Nat.zero_add] at tr
  exact (KeyWords.fits l t k n).mp ((bd z _ tr).trans cap)

variable [Fintype W] [Fintype X] (P : LimbProduct.Schedule W X)

theorem completed {v : Fin b → Block} (prod : Produced l k 0 G v)
    (fit : b ≤ KeyWords.size l t k) (hk : h ≤ b*m) {x : X}
    (ok : LimbSampling.run h (LimbProduct.program P)
      (LimbCutoff.take hk (LimbRate.flatten b e v)) = some x)
    (sub : G ⊆ H) (hg : Good xorRate H) :
    ReadGraph.parse (JointSelect.addr l t k) e P H = some x := by
  have issued : Produced l k 0 H v := by
    intro i
    obtain ⟨z,ht,eq⟩ := prod i
    exact ⟨z,mono xorRate sub ht,eq⟩
  exact ReadGraph.complete _ _ _ _ _ hg ⟨h,_,_,visible e issued fit hk,ok⟩

def sample (v : Fin (n+1) → Block) : Option X :=
  LimbSampling.run ((n+1)*m) (LimbProduct.program P) (LimbRate.flatten (n+1) e v)

def setup (l : Label) (k : Key) (n : ℕ) (e : Block ≃ (Fin m → W))
    (P : LimbProduct.Schedule W X) : Query (Option X) :=
  request l k n none (fun v => .done (sample e P v))

variable {out : Ω → Option X} {logs : Ω → Graph} {s : Finset Ω} {w : Ω}

theorem returned
    (r : Run xorRate t out logs G (setup l k n e P) s) (hw : w ∈ s)
    (can : G.card + (padded l k).length + n ≤ t ∨ out w ≠ none) :
    ∃ v : Fin (n+1) → Block, Produced l k 0 (logs w) v ∧ out w = sample e P v ∧
      (logs w).card ≤ G.card+(padded l k).length+n := by
  obtain ⟨v,J,u,_,cap,prod,hu,hnext⟩ :=
    ReadGraphFrames.blocks l k n (next:=fun v => .done (sample e P v)) r hw can
  cases hnext with
  | done emit =>
    obtain ⟨eq,eqG⟩ := emit w hu
    rw [eqG]
    exact ⟨v,prod,eq,cap⟩

theorem enough (r : Run xorRate t out logs ∅ (setup l k n e P) s) (hw : w ∈ s)
    (fit : n+1 ≤ KeyWords.size l t k) :
    ∃ v : Fin (n+1) → Block, Produced l k 0 (logs w) v ∧ out w = sample e P v ∧
      (logs w).card ≤ (padded l k).length+n := by
  have budget : (∅ : Graph).card + (padded l k).length + n ≤ t := by
    unfold KeyWords.size at fit
    rw [card_empty]
    omega
  simpa only [card_empty,Nat.zero_add] using returned e P r hw (.inl budget)

theorem success (r : Run xorRate t out logs ∅ (setup l k n e P) s) (hw : w ∈ s)
    {x : X} (ok : out w = some x) :
    ReadGraph.parse (JointSelect.addr l t k) e P (logs w) = some x := by
  obtain ⟨v,prod,eq,_⟩ := returned e P r hw (.inr (by rw [ok]; nofun))
  obtain ⟨d,home,_⟩ := RawBuild.compile r
  obtain ⟨bd,cap⟩ := StreamBound.limit home StreamBound.start (by simp) hw
  have fit := fit_of_log prod bd cap
  have past := (PermCells.final_log home hw).1
  exact completed e P prod fit (le_refl _) (eq.symm.trans ok) Subset.rfl
    (PermSteps.maintained xorRate past (initial xorRate))

theorem later (r : Run xorRate t out logs ∅ (setup l k n e P) s) (hw : w ∈ s)
    {x : X} (ok : out w = some x) (sub : logs w ⊆ H) (hg : Good xorRate H) :
    ReadGraph.parse (JointSelect.addr l t k) e P H = some x :=
  ReadGraph.stable _ _ _ sub (ReadGraphPath.functional hg) (success e P r hw ok)

end CST2.ReadGraphFramesSetup
#print axioms CST2.ReadGraphFramesSetup.visible
#print axioms CST2.ReadGraphFramesSetup.fit_of_log
#print axioms CST2.ReadGraphFramesSetup.completed
#print axioms CST2.ReadGraphFramesSetup.returned
#print axioms CST2.ReadGraphFramesSetup.enough
#print axioms CST2.ReadGraphFramesSetup.success
#print axioms CST2.ReadGraphFramesSetup.later
