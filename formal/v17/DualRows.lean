import HybridExperiment

/-! A frozen, possibly incomplete table derived from a root registration.
The message format is fixed before the requests. Only requested leaves
need authentication. Their multiplicity and order are preserved, even when
the verifier authenticates the deduplicated set in one multiproof. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DualRows
open HybridExperiment
open HybridRawWire (Block)
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500

structure Format (Spec E : Type) (n : ℕ) where
  blocks : Spec → ℕ
  tree : Spec
  root : HybridTargets.State
  route : Fin n → List Bool
  decode : Fin n → List Block → Option E

variable {Ω X Spec E : Type} [Fintype Ω] {p t n s : ℕ} {r : HybridLocal.Profile}
  {g : Gates Ω p t r} (v : View Spec X g) (w : Ω) (d : Format Spec E n)

/-- The root's birth time is part of the frozen log. The request list
and the claimed answer never determine which rows are visible. -/
def lookup (i : Fin n) : Option E :=
  (HybridFreezePath.frozen (v.logs w) d.blocks d.tree d.root (d.route i)).bind (d.decode i)

abbrev N := {i : Fin n // (lookup v w d i).isSome}

def addr : N v w d ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩

def Y (j : N v w d) : E := (lookup v w d j.val).get j.property

def Auth (i : Fin n) (e : E) : Prop :=
  ∃ bs, HybridFreezePath.Auth (v.logs w) d.blocks d.tree d.root (d.route i) bs ∧
    d.decode i bs = some e

def Accepted (draw : Fin s → Fin n) (vals : Fin s → E) : Prop :=
  ∀ i, Auth v w d (draw i) (vals i)

theorem at_addr (j : N v w d) :
    lookup v w d (addr v w d j) = some (Y v w d j) :=
  (Option.some_get j.property).symm

theorem recover (hs : Snapshot v w) {i : Fin n} {e : E} (h : Auth v w d i e) :
    lookup v w d i = some e := by
  obtain ⟨bs,ha,hd⟩ := h
  unfold lookup
  rw [hs _ _ _ _ _ ha]
  exact hd

theorem unique (hs : Snapshot v w) {i : Fin n} {e e' : E}
    (h : Auth v w d i e) (h' : Auth v w d i e') : e = e' :=
  Option.some.inj ((recover v w d hs h).symm.trans (recover v w d hs h'))

theorem visible {i : Fin n} {e : E} (h : lookup v w d i = some e) :
    ∃! j, addr v w d j = i ∧ Y v w d j = e := by
  let j : N v w d := ⟨i, by rw [h]; rfl⟩
  exact ⟨j, ⟨rfl, Option.some.inj ((at_addr v w d j).symm.trans h)⟩,
    fun _ hk => (addr v w d).injective hk.1⟩

theorem rows (hs : Snapshot v w) {draw : Fin s → Fin n} {vals : Fin s → E}
    (h : Accepted v w d draw vals) :
    (∀ i, draw i ∈ univ.map (addr v w d)) ∧
      ∀ i, ∃ j, addr v w d j = draw i ∧ Y v w d j = vals i := by
  have hits := fun i => (visible v w d (recover v w d hs (h i))).exists
  refine ⟨fun i => ?_,hits⟩
  obtain ⟨j,hj,_⟩ := hits i
  exact mem_map.mpr ⟨j,mem_univ _,hj⟩

theorem repeated (hs : Snapshot v w) {draw : Fin s → Fin n} {vals : Fin s → E}
    (h : Accepted v w d draw vals) {i j : Fin s} (he : draw i = draw j) :
    vals i = vals j := by
  exact unique v w d hs (h i) (he.symm ▸ h j)

/-- Verifying one payload per distinct index certifies every occurrence
using that index's same decoded value. No challenge is discarded. -/
theorem expand (draw : Fin s → Fin n) (values : Fin n → E)
    (h : ∀ i ∈ univ.image draw, Auth v w d i (values i)) :
    Accepted v w d draw (values ∘ draw) :=
  fun j => h _ (mem_image.mpr ⟨j,mem_univ j,rfl⟩)

end CST2.DualRows
