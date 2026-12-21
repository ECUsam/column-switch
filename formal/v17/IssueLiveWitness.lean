import IssueLive

/-! Distinct keys allow the witnesses for separate line comparisons
to be assembled into a single tape. Unused coordinates are arbitrary. -/
open scoped Classical
noncomputable section
namespace CST2.IssueLiveWitness
open IssueCall IssueCursor FramedKey JointCodec FlowCore FlowDraw PhaseKeys
open WorkNumbers IssueLive
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000

variable {P R : Type} {l : Label} {t : ℕ} {r : Profile}
    {labels : GateTape.Labels P (Ordinary R t)} {stage : P → StageId r}
    [Nonempty (K P R)] (xs : List (Line l labels stage))
    (X B : Type) [Nonempty X] [Nonempty B]

theorem combine (uniq : (xs.map key).Nodup)
    (each : ∀ c ∈ xs, ∃ y, Good X B c y) :
    ∃ w : ∀ j, Cell l labels X B j, ∀ c ∈ xs, Good X B c (w (key c)) := by
  induction xs with
  | nil => exact ⟨fun _ => Classical.arbitrary _,by simp⟩
  | cons c cs ih =>
    rw [List.map_cons,List.nodup_cons] at uniq
    obtain ⟨y,pass⟩ := each c List.mem_cons_self
    obtain ⟨w,ok⟩ := ih uniq.2 (fun d hd => each d (List.mem_cons_of_mem _ hd))
    refine ⟨Function.update w (key c) y,?_⟩
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [Function.update_self]
      exact pass
    · have ne : key d ≠ key c := fun eq => uniq.1 (List.mem_map.mpr ⟨d,hd,eq⟩)
      rw [Function.update_of_ne ne]
      exact ok d hd

theorem exists_success (a b : ℕ) (uniq : (xs.map key).Nodup) :
    (∃ w : ∀ j, Cell l labels X B j,
      (source xs).output (GateOrder.state (ctrl xs X B a) w t
        (start (driver (source xs)) a b)).2 = [()]) ↔
    xs.length ≤ t ∧ (xs.map IssueLive.fee).sum ≤ t-a-b ∧ ∀ c ∈ xs, ∃ y, Good X B c y := by
  constructor
  · rintro ⟨w,pass⟩
    obtain ⟨len,fit,good⟩ := (iff_success xs X B a b w).mp pass
    exact ⟨len,fit,fun c hc => ⟨_,good c hc⟩⟩
  · rintro ⟨len,fit,each⟩
    obtain ⟨w,good⟩ := combine xs X B uniq each
    exact ⟨w,success xs X B a b w len fit good⟩

end CST2.IssueLiveWitness
#print axioms CST2.IssueLiveWitness.combine
#print axioms CST2.IssueLiveWitness.exists_success
