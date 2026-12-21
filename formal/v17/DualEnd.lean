import ProtocolPath
import HonestRows
import PathEvents

/-! Hybrid, Appendix D.3. Verify seven transmitted differences against
each distinct frozen leaf. All 32 draws (including repeated addresses)
enter the batch, which is followed by eight ordinary quadratics.
The reverse program needs neither a terminal cancellation exception nor
an assumed equality between its accumulated weight and its residual. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualEnd
open Tensor HonestBatch HonestRun HonestRows HonestEnd ReverseBatch ProtocolPath
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {E : Type} [Field E]

/-- The only two links to the preceding switch are identities as functions
on the whole vector space. They assert no agreement or extraction. -/
structure Terminal (a : State E (Vec E 8) 8192) where
  D : Fin 8192 → Vec E 8
  col : Fin 8192 → Fin 8 → E
  order : Fin 8 ≃ Word Bool 3
  point3 : Word E 3
  w : Vec E 8
  ν : E
  delta : ∀ y, a.delta y = dot w y - ν
  residual : ∀ y i, a.residual y i = dot (D i) y - dot (weights order point3) (col i)
  x : Vec E 8
  d : Fin 32 → Fin 8192
  diff : Fin 8192 → Fin 7 → E
  η : Fin 32 → E
  t : Word E 8
  fs : List (Packet E)

variable {a : State E (Vec E 8) 8192} (z : Terminal a)

def leaf (i : Fin 8192) : Fin 8 → E :=
  Packing.decode (weights z.order z.point3) (dot (z.D i) z.x,z.diff i)

def opened : Prop :=
  ∀ i ∈ univ.image z.d, i ∈ a.present ∧ z.col i = leaf z i

def updated : Vec E 8 :=
  fun b => z.w b + ∑ r, z.η r * z.D (z.d r) b

def declared : E :=
  z.ν + dot z.η (fun r => dot (z.D (z.d r)) z.x)

def observed : E :=
  z.ν + dot z.η (fun r => dot (weights z.order z.point3) (z.col (z.d r)))

def arithmetic : Prop :=
  ordinary 8 z.t z.fs ∧
  checks z.fs (declared z) (value 8 z.x z.t * value 8 (updated z) z.t)

def accept : Prop := opened z ∧ arithmetic z

abbrev draw : Fin 32 → Fin 8192 := z.d

def checkedOnly : Prop :=
  arithmetic z ∧ ∀ i ∈ univ.image z.d, z.col i = leaf z i

theorem authenticate (ha : arithmetic z)
    (hc : ∀ r, z.d r ∈ a.present ∧ z.col (z.d r) = leaf z (z.d r)) :
    accept z := by
  refine ⟨?_,ha⟩
  intro i hi
  obtain ⟨r,_,rfl⟩ := mem_image.mp hi
  exact hc r

theorem ready (ha : checkedOnly z) (hp : ∀ r, draw z r ∈ a.present) : accept z :=
  authenticate z ha.1 fun r =>
    ⟨hp r,ha.2 (z.d r) (mem_image.mpr ⟨r,mem_univ _,rfl⟩)⟩

def bad : Prop :=
  ReverseEnd.miss a 640 z.x z.d ∨ ¬safe 8 z.x (updated z) z.fs

/-- Exactly the last sample and the ordinary fold tests, in order. -/
def events : List Prop :=
  ReverseEnd.miss a 640 z.x z.d :: PathEvents.endTests 8 z.x (updated z) z.fs

theorem all : PathEvents.hit (events z) ↔ bad z := by
  rw [events,PathEvents.cons,PathEvents.terminal]
  rfl

theorem count {k : ℕ} (x w : Vec E k) (t : Word E k) (fs : List (Packet E))
    (h : ordinary k t fs) : (PathEvents.endTests k x w fs).length = k := by
  induction k generalizing fs with
  | zero => simp [PathEvents.endTests]
  | succ n ih =>
    cases fs with
    | nil => simp [ordinary] at h
    | cons f fs =>
      rw [ordinary] at h
      rw [PathEvents.endTests,List.length_cons,ih _ _ _ _ h.2.2.2]

theorem nine (ha : arithmetic z) : (events z).length = 9 := by
  rw [events,List.length_cons,count _ _ _ _ ha.1]

/-- Authenticating just one leaf at a repeated address suffices. -/
theorem sampled (h : opened z) (r : Fin 32) :
    z.d r ∈ a.present ∧ dot (weights z.order z.point3) (z.col (z.d r)) =
      dot (z.D (z.d r)) z.x := by
  obtain ⟨hp,he⟩ := h (z.d r) (mem_image.mpr ⟨r,mem_univ _,rfl⟩)
  refine ⟨hp,?_⟩
  rw [he]
  exact congrArg Prod.fst (Packing.encode_decode (weights z.order z.point3)
    (dot (z.D (z.d r)) z.x,z.diff (z.d r)) (weights_sum z.order z.point3))

theorem zero_sample (h : opened z) :
    (a.residual z.x ∘ z.d) = 0 := by
  funext r
  change a.residual z.x (z.d r) = 0
  rw [z.residual,(sampled z h r).2,sub_self]

theorem equal_claims (h : opened z) : observed z = declared z := by
  unfold observed declared
  rw [show (fun r => dot (weights z.order z.point3) (z.col (z.d r))) =
      (fun r => dot (z.D (z.d r)) z.x) from funext fun r => (sampled z h r).2]

/-- There is no terminal batch cancellation event on an authenticated
transcript. This applies to every coefficient vector. -/
theorem no_cancel (h : opened z) (η : Fin 32 → E) :
    ¬ ReverseEnd.cancel a z.x z.d η := by
  have hz := zero_sample z h
  have hp : ∀ r, a.residual z.x (z.d r) = 0 := fun r => congrFun hz r
  simp [ReverseEnd.cancel,ReverseEnd.total,hz,hp]

theorem wire :
    ReverseEnd.total a z.x z.d z.η = dot (updated z) z.x - observed z := by
  have hu : dot (updated z) z.x = dot z.w z.x +
      dot z.η (fun r => dot (z.D (z.d r)) z.x) :=
    HonestBatch.update z.D z.d z.η z.x z.w _ _ rfl (fun _ => rfl)
  rw [hu,observed,ReverseEnd.total,z.delta]
  have h : (∑ r, a.residual z.x (z.d r) * z.η r) =
      dot z.η (fun r => dot (z.D (z.d r)) z.x) -
      dot z.η (fun r => dot (weights z.order z.point3) (z.col (z.d r))) := by
    unfold dot
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro r _
    rw [z.residual, mul_comm, mul_sub]
    rfl
  rw [h]
  ring

theorem recover (ha : accept z) (ok : ¬bad z) : valid a 640 z.x := by
  refine ReverseEnd.terminal 640 z.d a z.x (updated z) z.η (observed z) z.t z.fs
    (wire z) ⟨fun r => (sampled z ha.1 r).1,ha.2.1,?_⟩ ?_
  · rw [equal_claims z ha.1]
    exact ha.2.2
  · rintro (h|h|h)
    · exact ok (.inl h)
    · exact no_cancel z ha.1 z.η h
    · exact ok (.inr h)

variable [Fintype E]

def path : Path E a 640 0 :=
  .last a z.d z.x (updated z) z.η (observed z) z.t z.fs (wire z)

theorem checked (ha : accept z) : (program (path z)).accept := by
  change ReverseEnd.accepted z.d a z.x (updated z) (observed z) z.t z.fs
  rw [equal_claims z ha.1]
  exact ⟨fun r => (sampled z ha.1 r).1,ha.2⟩

theorem clean (ha : accept z) (ok : ¬bad z) : ¬ (program (path z)).bad := by
  change ¬ ReverseEnd.fault 640 z.d a z.x (updated z) z.η z.fs
  rintro (h|h|h)
  · exact ok (.inl h)
  · exact no_cancel z ha.1 z.η h
  · exact ok (.inr h)

theorem run : (program (path z)).run () = some z.x := rfl

end CST2.DualEnd
