import WireSlot

/-! Both chains use one algebraic edge lemma. q is the pre-challenge
packet and contains neither the challenge nor any later message. -/
noncomputable section
open Finset CST2.Tensor ColumnSwitch Polynomial
open scoped Classical
namespace RationalSwitch.Wire
open Compose Numeric
set_option maxHeartbeats 2800000
set_option maxRecDepth 6600
variable {B F K I O C : Type} [Field B] [Field F] [Field K] [Algebra B K] [Algebra F K]
  [Fintype F] [Fintype K] {k l c : Bool} (d : HeadCode F K k l) (e : Layout K)

variable {Y : Type} (books : Y → Book B F K I O C l c)
    (i : I) (stop : Y → I → Prop) (logs : Y → History I) {Z : Type} [Fintype Z]

theorem firstRead (j : Fin 9) (v : Y ≃ Z × K)
    (q : RoundData K (Rows (Fin 32) (rest 9 (j.val + 1))))
    (bound : BoundAt d e books i (.first j v q)) (seen : ∀ y, i ∈ (logs y).keys) :
    Stream.Evidence k l c (runs d e books stop) logs i := by
  have one := fixedAt d e books i _ stop bound (st := .first j) rfl
  refine .quadratic (.first j) (.inl ⟨j,rfl⟩) one seen (q_size d) v (fun _ => q) ?_
  intro z x o run key ht
  obtain ⟨hq,hx⟩ := (bound _ o (.first j) key ht).2
  rw [v.apply_symm_apply] at hx
  let s := (books (v.symm (z,x))).opening o
  have eq := edges (initial d e s) s.early j
  dsimp only at eq
  change packet (initial d e s) s.early j = q at hq
  change (s.early j).z = x at hx
  rw [hq, hx] at eq
  exact ⟨eq.1,eq.2⟩

theorem lastRead (j : Fin 5) (v : Y ≃ Z × K)
    (q : RoundData K (Rows Unit (rest 5 (j.val + 1))))
    (bound : BoundAt d e books i (.last j v q)) (seen : ∀ y, i ∈ (logs y).keys) :
    Stream.Evidence k l c (runs d e books stop) logs i := by
  have one := fixedAt d e books i _ stop bound (st := .last j) rfl
  refine .quadratic (.last j) (.inr ⟨j,rfl⟩) one seen (q_size d) v (fun _ => q) ?_
  intro z x o run key ht
  obtain ⟨hq,hx⟩ := (bound _ o (.last j) key ht).2
  rw [v.apply_symm_apply] at hx
  let s := (books (v.symm (z,x))).opening o
  have eq := edges (finalState d e s) s.late j
  dsimp only at eq
  change packet (finalState d e s) s.late j = q at hq
  change (s.late j).z = x at hx
  rw [hq, hx] at eq
  exact ⟨eq.1,eq.2⟩

end RationalSwitch.Wire

