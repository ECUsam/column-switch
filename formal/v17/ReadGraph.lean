import SamplerRead
import ReadGraphPath
import ReadGraphScan

/-! The setup parser follows traced edges of the concrete permutation
graph, in block and lane order. It is partial. In particular, a missing
required word is not filled by a dummy value. On legal logs it succeeds
exactly when a completed visible prefix exists. -/
noncomputable section
namespace CST2.ReadGraph
open StreamFramed FramedKey PermPath PermLog SamplerRead
set_option maxHeartbeats 2600000
set_option maxRecDepth 8900

variable {X W : Type} {m n t : ℕ} {l : Label}
    (addr : Fin n ↪ Address l t) (e : PadKey.Block ≃ (Fin m → W))

def word (G : Graph) (a : Fin (n*m)) : Option W :=
  let i : Fin n × Fin m := finProdFinEquiv.symm a
  (ReadGraphPath.walk G (PadKey.reversePath l (addr i.1).val)).map (fun z => e z.1 i.2)

variable {k : ℕ} {hk : k ≤ n*m} {v : Fin k → W}

theorem seen (G : Graph) (h : ReadGraphScan.Reads (word addr e G) hk v) :
    Seen addr e G k hk v := by
  intro a
  let i : Fin n × Fin m := finProdFinEquiv.symm (Fin.castLE hk a)
  have h₁ := h a
  change (ReadGraphPath.walk G (PadKey.reversePath l (addr i.1).val)).map
    (fun z => e z.1 i.2) = some (v a) at h₁
  cases hw : ReadGraphPath.walk G (PadKey.reversePath l (addr i.1).val) with
  | none => rw [hw] at h₁; contradiction
  | some z =>
    rw [hw] at h₁
    exact ⟨z,ReadGraphPath.sound hw,Option.some.inj h₁⟩

theorem recovered (G : Graph) (hg : ReadGraphPath.Functional G)
    (h : Seen addr e G k hk v) : ReadGraphScan.Reads (word addr e G) hk v := by
  intro a
  obtain ⟨z,tr,hz⟩ := h a
  let i : Fin n × Fin m := finProdFinEquiv.symm (Fin.castLE hk a)
  change (ReadGraphPath.walk G (PadKey.reversePath l (addr i.1).val)).map
    (fun z => e z.1 i.2) = some (v a)
  rw [ReadGraphPath.complete hg tr]
  exact congrArg some hz

variable [Fintype W] [Fintype X] (P : LimbProduct.Schedule W X)

def parse (G : Graph) : Option X :=
  ReadGraphScan.scan (n*m) (LimbProduct.program P) (word addr e G)

theorem sound (G : Graph) (x : X) (h : parse addr e P G = some x) :
    Parsed addr e P G x := by
  obtain ⟨k,hk,v,rd,ok⟩ := ReadGraphScan.sound _ _ _ h
  exact ⟨k,hk,v,seen addr e G rd,ok⟩

theorem of_visible (G : Graph) (x : X) (hg : ReadGraphPath.Functional G)
    (h : Parsed addr e P G x) : parse addr e P G = some x := by
  obtain ⟨k,hk,v,hv,ok⟩ := h
  exact ReadGraphScan.complete _ _ _ hk v (recovered addr e G hg hv) ok

theorem complete (G : Graph) (x : X) (hg : Good xorRate G) :
    Parsed addr e P G x → parse addr e P G = some x :=
  of_visible addr e P G x (ReadGraphPath.functional hg)

theorem correct (G : Graph) (x : X) (past : PermSteps.Later xorRate ∅ G) :
    parse addr e P G = some x ↔ Parsed addr e P G x :=
  ⟨sound addr e P G x,
    complete addr e P G x (PermSteps.maintained xorRate past (initial xorRate))⟩

theorem absent (G : Graph) (past : PermSteps.Later xorRate ∅ G) :
    parse addr e P G = none ↔ ¬ ∃ x, Parsed addr e P G x := by
  constructor
  · rintro h ⟨x,hx⟩
    have eq := (correct addr e P G x past).mpr hx
    rw [h] at eq
    contradiction
  · intro h
    cases eq : parse addr e P G with
    | none => rfl
    | some x => exact (h ⟨x,sound addr e P G x eq⟩).elim

theorem unique (G : Graph) (hg : ReadGraphPath.Functional G) {x y : X}
    (hx : Parsed addr e P G x) (hy : Parsed addr e P G y) : x = y :=
  Option.some.inj ((of_visible addr e P G x hg hx).symm.trans
    (of_visible addr e P G y hg hy))

theorem stable {G H : Graph} (sub : G ⊆ H) (hh : ReadGraphPath.Functional H)
    {x : X} (h : parse addr e P G = some x) : parse addr e P H = some x := by
  apply of_visible addr e P H x hh
  obtain ⟨k,hk,v,rd,ok⟩ := sound addr e P G x h
  refine ⟨k,hk,v,?_,ok⟩
  intro a
  obtain ⟨z,tr,hz⟩ := rd a
  exact ⟨z,mono xorRate sub tr,hz⟩

end CST2.ReadGraph
#print axioms CST2.ReadGraph.seen
#print axioms CST2.ReadGraph.recovered
#print axioms CST2.ReadGraph.sound
#print axioms CST2.ReadGraph.of_visible
#print axioms CST2.ReadGraph.complete
#print axioms CST2.ReadGraph.correct
#print axioms CST2.ReadGraph.absent
#print axioms CST2.ReadGraph.unique
#print axioms CST2.ReadGraph.stable
