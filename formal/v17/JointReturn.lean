import FramedProfile

/-! Postprocess the simulated output only. Replays, branching laws,
inserted edges, ordinary stops and both budget cutoffs are preserved. -/
open scoped Classical
noncomputable section
namespace CST2.JointReturn
open PermProgram PermLog PermPath FramedKey
set_option maxHeartbeats 3700000
set_option maxRecDepth 7200

variable {A U W : Type}

def map (f : U → W) : Program A U → Program A W
  | .done u => .done (f u)
  | @Program.coin _ _ _ _ k next => .coin k (fun x => map f (next x))
  | .ask x cut next => .ask x (f cut) (fun y => map f (next y))
  | .invert y cut next => .invert y (f cut) (fun x => map f (next x))

variable {Ω R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t : ℕ} {mix : R → R ≃ R} {out : Ω → U} {logs : Ω → Log R D}
  {G : Log R D} {s : Finset Ω} {c : Program (R × D) U}

theorem mapped (f : U → W) (h : RawTrace.Run mix t out logs G c s) :
    RawTrace.Run mix t (fun w => f (out w)) logs G (map f c) s := by
  induction h with
  | done emit =>
    rw [map]
    exact .done (fun u hu => ⟨congrArg f (emit u hu).1,(emit u hu).2⟩)
  | coin ans law _ ih =>
    rw [map]
    exact .coin ans law ih
  | replay e _ ih =>
    rw [map]
    exact .replay e ih
  | reverse e _ ih =>
    rw [map]
    exact .reverse e ih
  | capped fresh full emit =>
    rw [map]
    exact .capped fresh full (fun u hu => ⟨congrArg f (emit u hu).1,(emit u hu).2⟩)
  | limited fresh full emit =>
    rw [map]
    exact .limited fresh full (fun u hu => ⟨congrArg f (emit u hu).1,(emit u hu).2⟩)
  | ask hr hd hp ht hg hx ans law _ ih =>
    rw [map]
    exact .ask hr hd hp ht hg hx ans law ih
  | invert hr hd hp ht hg hy ans law _ ih =>
    rw [map]
    exact .invert hr hd hp ht hg hy ans law ih

theorem sample {S B : Type} [Nonempty U] (l : Label) (ht : t ≤ 2^128)
    (c : Program (PadKey.Block × Capacity) U) (f : U → CheckedLog.End S B U) :
    ∃ law : FramedProfile.Sampled l t (map f c), ∀ w, ∃ a, law.out w = f a := by
  obtain ⟨n,hn,g,logs,tr,times,rd,_⟩ := StreamFramed.run l ht c
  exact ⟨⟨n,hn,fun w => f (g w),logs,mapped f tr,times,rd⟩,fun w => ⟨g w,rfl⟩⟩

end CST2.JointReturn
#print axioms CST2.JointReturn.mapped
#print axioms CST2.JointReturn.sample
