import HybridExperiment

/-! An inverse lookup of a work input scans raw queries and reads the
challenge and nonce from the logged first block. The lookup argument
is the final compression input. It does not contain either field. -/
open scoped Classical
noncomputable section
namespace CST2.DualWork
open HybridExperiment HybridTargets HybridRawWire FramedKey
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000

def parseWork (b : Block) : Work :=
  (⟨b.val.take 32, by simp [b.property]⟩,
   ⟨readLE ((b.val.drop 32).take 8) % 256^8, Nat.mod_lt _ (by decide)⟩)

theorem parse_start (u : Work) : parseWork (start u) = u := by
  apply Prod.ext
  · apply Subtype.ext
    change (start u).val.take 32 = _
    rw [work_bytes, List.take_left' u.1.property]
  · apply Fin.ext
    change readLE (((start u).val.drop 32).take 8) % 256^8 = u.2.val
    rw [work_bytes, List.drop_left' u.1.property, List.take_left' (le_length 8 _),
      read_le _ _ u.2.isLt,Nat.mod_eq_of_lt u.2.isLt]

def findInput (test : Work → Prop) : List Query → Option Work
  | [] => none
  | q::rest =>
    let u := parseWork q.2
    if test u then some u else findInput test rest

theorem search {test : Work → Prop} {u : Work}
    (pass : test u) (uniq : ∀ z, test z → z = u)
    (xs : List Query) (iv : State) (seen : (iv,start u) ∈ xs) :
    findInput test xs = some u := by
  induction xs with
  | nil => simp at seen
  | cons q xs ih =>
    change (if test (parseWork q.2) then some (parseWork q.2) else findInput test xs) = _
    split
    · rename_i h
      exact congrArg some (uniq _ h)
    · rename_i h
      rcases List.mem_cons.mp seen with he|hs
      · subst q
        exact (h (by simpa only [parse_start] using pass)).elim
      · exact ih hs

variable {Ω X Spec : Type} [Fintype Ω] {p t : ℕ}
    {g : Gates Ω p t .hybrid} (v : View Spec X g) (w : Ω)

def finishAt (u : Work) : Query := ((v.logs w).compress (v.iv, start u), endBlock)

def earlier (y : Query) (u : Work) : Prop :=
  (v.iv, start u) ∈ v.queries w ∧
    arrival (v.queries w) (v.iv,start u) < arrival (v.queries w) y ∧
    finishAt v w u = y

def recoverAt (y : Query) : Option Work :=
  findInput (earlier v w y) (v.queries w)

theorem restoreInput (hr : Receipts v w) (y : Query) (hy : y ∈ v.queries w)
    (u : Work) (hu : earlier v w y u) :
    recoverAt v w y = some u ∧ ∀ z, earlier v w y z → z = u := by
  have hf : y ∈ HybridRaw.finals (format v.iv) (v.logs w).compress (v.queries w) :=
    (HybridRaw.mem_finals _ _).mpr ⟨hy,(v.iv,start u),hu.1,⟨rfl,u,rfl⟩,hu.2⟩
  have uniq : ∀ z, earlier v w y z → z = u := fun _ h => (hr y hf).unique h hu
  exact ⟨search hu uniq (v.queries w) v.iv hu.1,uniq⟩

theorem chronological (ok : HybridTargetsFrame.Ready v.iv (v.logs w))
    (u : Work) (hs : (v.iv,start u) ∈ v.queries w)
    (hf : finishAt v w u ∈ v.queries w) :
    earlier v w (finishAt v w u) u := by
  have clear := HybridRawFreeze.clear (v.rows w) (v.parse w) ok.clean (v.label w)
  exact ⟨hs,HybridRaw.work_order _ _ clear hs ⟨rfl,u,rfl⟩ hf,rfl⟩

end CST2.DualWork
