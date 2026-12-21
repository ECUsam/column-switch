import DualRows

/-! The visible mask and the table computed from a registered root have a
pointwise description. Off the mask a program may store any filler value.
The exact partial table suffices to restore all sampled values. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualRows
open HybridExperiment
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500

variable {Ω X Spec E : Type} [Fintype Ω] {p t n s : ℕ} {r : HybridLocal.Profile}
  {g : Gates Ω p t r} (v : View Spec X g) (w : Ω) (d : Format Spec E n)

def Loaded (present : Finset (Fin n)) (col : Fin n → E) : Prop :=
  present = univ.map (addr v w d) ∧ ∀ j, col (addr v w d j) = Y v w d j

def read (fallback : E) (i : Fin n) : E := (lookup v w d i).getD fallback

theorem loaded (fallback : E) :
    Loaded v w d (univ.map (addr v w d)) (read v w d fallback) := by
  refine ⟨rfl,fun j => ?_⟩
  unfold read
  rw [at_addr]
  rfl

variable {present : Finset (Fin n)} {col : Fin n → E} {draw : Fin s → Fin n}

theorem agree (hl : Loaded v w d present col) (i : Fin n) :
    lookup v w d i = if i ∈ present then some (col i) else none := by
  rw [hl.1]
  split
  · rename_i hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    rw [hl.2]
    exact at_addr v w d j
  · rename_i hi
    cases h : lookup v w d i with
    | none => rfl
    | some e =>
      obtain ⟨j,hj,_⟩ := (visible v w d h).exists
      exact False.elim (hi (mem_map.mpr ⟨j,mem_univ _,hj⟩))

theorem loaded_of_agree
    (a : ∀ i, lookup v w d i = if i ∈ present then some (col i) else none) :
    Loaded v w d present col := by
  have hit : ∀ j, addr v w d j ∈ present ∧ col (addr v w d j) = Y v w d j := by
    intro j
    have h := at_addr v w d j
    rw [a] at h
    split at h
    · exact ⟨by assumption,Option.some.inj h⟩
    · contradiction
  refine ⟨?_,fun j => (hit j).2⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,_⟩ := (visible v w d ((a i).trans (ite_eq_left hi))).exists
    exact mem_map.mpr ⟨j,mem_univ _,hj⟩
  · intro hi
    obtain ⟨j,_,rfl⟩ := mem_map.mp hi
    exact (hit j).1

theorem sampled (hs : Snapshot v w)
    (a : ∀ i, lookup v w d i = if i ∈ present then some (col i) else none)
    {vals : Fin s → E} (h : Accepted v w d draw vals) :
    ∀ i, draw i ∈ present ∧ col (draw i) = vals i := by
  intro i
  have he := recover v w d hs (h i)
  rw [a] at he
  split at he
  · exact ⟨by assumption, Option.some.inj he⟩
  · contradiction

theorem opened (hs : Snapshot v w) (hl : Loaded v w d present col)
    {values : Fin n → E}
    (ha : ∀ i ∈ univ.image draw, Auth v w d i (values i)) :
    ∀ i ∈ univ.image draw, i ∈ present ∧ col i = values i := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact sampled v w d hs (agree v w d hl) (expand v w d draw values ha) j

end CST2.DualRows
