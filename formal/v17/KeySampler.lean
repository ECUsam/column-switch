import KeyWords

/-! Transcript reads can be certified by paths in the finite permutation
graph and a successful deterministic parse of the observed words.
The block and byte positions are recovered from the prefix index. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.KeySampler
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView CheckedLog RawProfile
open StreamFramed FramedProfile FramedLayout StreamGroup KeyWords GatePath
set_option maxHeartbeats 4300000
set_option maxRecDepth 8000

variable {J S B H P U : Type} [DecidableEq J] {Y T : J → Type}
    {t : ℕ} {r : Profile} {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
    [∀ j, Fintype (Y j)] [Fintype J]
    (A : Ledger M s D r t S B) {c : Experiment S B U} (law : Sampled A.l t c)
    (group : Address A.l t → J) (read : ∀ j, Y j ≃ (Cell group j → PadKey.Block) × T j)
    {ctx : executions Y → U} {layout : Layout A ctx law}
    (matchKey : KeyRefine.Matches A law group read ctx layout)
    (j : J) (k : Key) (h : Own group j k) (w : executions Y)

include matchKey in
theorem block_at [Unique (T j)] (i : Fin (KeyWords.size A.l t k))
    (z : PadKey.Block × Capacity)
    (tr : PermLog.Trace xorRate (A.graph w) z (PadKey.reversePath A.l (k,i.val))) :
    z.1 = blocks group j k read h (w j) i := by
  obtain ⟨_,eq⟩ := KeyRefine.issued A law group read matchKey w k _ z tr
  have transport (a : Address A.l t) (b : J) (g : group a = b) :
      (read (group a) (w (group a))).1 ⟨a,rfl⟩ = (read b (w b)).1 ⟨a,g⟩ := by
    subst b
    rfl
  exact eq.trans (transport (addr k i) j ((h _).mpr rfl))

variable [Unique (T j)] {m n : ℕ} {W X : Type} [Fintype W] [Fintype X]
    (e : PadKey.Block ≃ (Fin m → W)) (cut : n ≤ KeyWords.size A.l t k * m)

def Observed (u : Fin n → W) :=
  ∀ i, let ix : Fin (KeyWords.size A.l t k) × Fin m := finProdFinEquiv.symm (Fin.castLE cut i)
       ∃ z, PermLog.Trace xorRate (A.graph w) z (PadKey.reversePath A.l (k,ix.1.val)) ∧
         e z.1 ix.2 = u i

omit [Fintype W] in
include matchKey in
theorem tapePrefix (u : Fin n → W) (hu : Observed A k w e cut u) :
    LimbCutoff.take cut (words group j k read h e (w j)) = u := by
  funext i
  let ix : Fin (KeyWords.size A.l t k) × Fin m := finProdFinEquiv.symm (Fin.castLE cut i)
  obtain ⟨z,tr,v⟩ := hu i
  have step := block_at A law group read matchKey j k h w ix.1 z tr
  change words group j k read h e (w j) (Fin.castLE cut i) = _
  have q : finProdFinEquiv (ix.1,ix.2) = Fin.castLE cut i :=
    finProdFinEquiv.apply_symm_apply _
  rw [← q,lookup]
  change e (blocks group j k read h (w j) ix.1) ix.2 = _
  rw [← step]
  exact v

include matchKey in
theorem aligned (u : Fin n → W) (hu : Observed A k w e cut u)
    (p : LimbProduct.Schedule W X) (x : X)
    (ok : LimbSampling.run n (LimbProduct.program p) u = some x)
    (d : PhaseKeys.Desk D r) (f : X → Prop)
    (test : d.test j (PhaseKeys.erase j w) =
      PhaseRule.prefixTest p f ∘ words group j k read h e) :
    PhaseHook.Aligned D d w j f x := by
  refine PhaseHook.Aligned.words (words group j k read h e) p n cut ?_ test
  rw [tapePrefix A law group read matchKey j k h w e cut u hu]
  exact ok

end CST2.KeySampler
#print axioms CST2.KeySampler.block_at
#print axioms CST2.KeySampler.tapePrefix
#print axioms CST2.KeySampler.aligned
