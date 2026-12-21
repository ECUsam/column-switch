import HybridTargets
import HybridFreezeCount

/-!
Instantiate the D.3 stop bound on the compressed log with actual CST3
level masks. A run cut off during the first 47 queries can still hit a
level target. It need not have initialized the remaining levels.
-/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HybridTargetsFrame
open HybridFreeze HybridTargets HybridFreezeCount
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {S B : Type} {m : ℕ} (iv : State) (L : Log S B State m)

/-- Unreached coordinates have an arbitrary default. Earlier forbidden
sets ignore such coordinates by the visible lemma. -/
def header (i : Level) : State :=
  if h : i.val < m then output L ⟨i.val,h⟩ else iv

def masks (i : Fin m) : Finset State :=
  if h : i.val < depths.length then forbidden iv (header iv L) ⟨i.val,h⟩ else ∅

/-- Structural framing only. Nothing here assumes collision-freedom. -/
structure Layout : Prop where
  initial : ∀ i, L.frame i = .level ↔ i.val < depths.length
  source : L.starts = starts iv (header iv L)

structure Ready : Prop where
  clean : Clean L
  fresh : ∀ i : Level, i.val < m → header iv L i ∉ forbidden iv (header iv L) i

theorem masks_le (i : Fin m) : (masks iv L i).card ≤ 212990 := by
  unfold masks
  split
  · exact forbidden_card _ _ _
  · simp

theorem masks_visible {m' : ℕ} (L' : Log S B State m')
    (i : Fin m) (i' : Fin m') (same : i.val = i'.val)
    (before : ∀ j : Fin m, ∀ k : Fin m', j.val = k.val → j < i → output L j = output L' k) :
    masks iv L i = masks iv L' i' := by
  unfold masks
  rw [same]
  split
  · apply visible
    intro j lt
    have hj : j.val < i'.val := lt
    have hj' : j.val < i.val := same.symm ▸ hj
    have a : j.val < m := hj'.trans i.isLt
    have b : j.val < m' := hj.trans i'.isLt
    rw [header,dite_eq_left a,header,dite_eq_left b]
    exact before _ _ rfl hj'
  · rfl

theorem initialized (shape : Layout iv L) (ok : Ready iv L) (reached : 47 ≤ m) :
    L.starts.card = 212990 := by
  rw [shape.source]
  apply starts_eq
  intro i
  apply ok.fresh
  exact i.isLt.trans_le (levels.le.trans reached)

/-- Distinct reached position indices have distinct starts. -/
theorem no_alias (ok : Ready iv L) (i j : Level) (hi : i.val < m) (hj : j.val < m)
    {u v : ℕ} (hu : u < 2 ^ depth i) (hv : v < 2 ^ depth j)
    (eq : shift (header iv L i) u = shift (header iv L j) v) :
    i = j ∧ u = v := by
  have aux : ∀ a b : Level, b.val < m → a < b → ∀ x,
      x ∈ coset a (header iv L a) → x ∈ coset b (header iv L b) → False := by
    intro a b hb hab x hx hy
    exact ok.fresh b hb (mem_union_right _ (mem_biUnion.mpr
      ⟨a,mem_filter.mpr ⟨mem_univ _,hab⟩,coset_cross hab hx hy⟩))
  have left : shift (header iv L i) u ∈ coset i (header iv L i) :=
    mem_image.mpr ⟨u,mem_range.mpr hu,rfl⟩
  have right : shift (header iv L i) u ∈ coset j (header iv L j) :=
    mem_image.mpr ⟨v,mem_range.mpr hv,eq.symm⟩
  rcases lt_trichotomy i j with lt|e|gt
  · exact False.elim (aux i j hj lt _ left right)
  · subst j
    refine ⟨rfl,?_⟩
    have ee := congrArg Fin.val eq
    rw [shift_val _ (small (i:=i) (mem_range.mpr hu)),
      shift_val _ (small (i:=i) (mem_range.mpr hv))] at ee
    have eh := congrArg (fun z => (header iv L i).val ^^^ z) ee
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] using eh
  · exact False.elim (aux j i hi gt _ right left)

theorem no_iv (ok : Ready iv L) (i : Level) (hi : i.val < m)
    {u : ℕ} (hu : u < 2 ^ depth i) : shift (header iv L i) u ≠ iv := by
  intro he
  apply ok.fresh i hi
  exact mem_union_left _ ((member_swap i _ _).mp
    (mem_image.mpr ⟨u,mem_range.mpr hu,he⟩))

theorem ready (shape : Layout iv L) (clear : ∀ i, output L i ∉ targets L (masks iv L) i) :
    Ready iv L := by
  refine ⟨HybridFreezeCount.clean clear,?_⟩
  intro i hi hit
  let k : Fin m := ⟨i.val,hi⟩
  have hk : k.val < depths.length := i.isLt
  apply clear k
  apply level_hit ((shape.initial k).mpr hk)
  rw [masks,dite_eq_left hk]
  have he : header iv L i = output L k := by rw [header,dite_eq_left hi]
  rw [he] at hit
  exact hit

variable {Ω X : Type} [Fintype Ω] [Fintype X]
  (K : ℕ) (m N U : Ω → ℕ) (logs : ∀ w, Log S B State (m w)) (e : ℕ → Ω ≃ X × State)

/-- The stop estimate including the initialization queries. The previsible
targets and the identifications of the fresh draw coordinates are explicit
inputs, with no conditioning on later success. -/
theorem expected (hm : ∀ w, m w ≤ K)
    (shapes : ∀ w, Layout iv (logs w))
    (regs : ∀ w s, (TreeCount.known (logs w).birth s (m w)).card ≤ N w + U w)
    (out : ∀ w i, output (logs w) i = (e i.val w).2)
    (prior : ∀ k, k < K → ∀ x u v,
      let F := fun w => HybridTargetsCost.padded (targets (logs w) (masks iv (logs w))) k
      F ((e k).symm (x,u)) = F ((e k).symm (x,v))) :
    ProductAverage.prob (fun w => ¬ Ready iv (logs w)) ≤
      (∑ w, (((m w).choose 2 + m w * (N w + U w) + m w * 212990 : ℕ) : ℚ) / (2^256 : ℚ))
        / Fintype.card Ω := by
  have he : (Fintype.card State : ℚ) = 2^256 := by
    rw [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← he]
  refine HybridTargetsCost.expected K m N U
    (fun w => targets (logs w) (masks iv (logs w))) e _ hm ?_ ?_ prior
  · intro w i
    have hstart : (logs w).starts.card ≤ 212990 := by
      rw [(shapes w).source]
      apply starts_le
    exact HybridFreezeCount.cap hstart (fun j _ => masks_le iv (logs w) j) (regs w) i
  · intro w hw
    by_contra h
    apply hw
    apply ready iv (logs w) (shapes w)
    intro i hi
    exact h ⟨i,(out w i) ▸ hi⟩

end CST2.HybridTargetsFrame
#print axioms CST2.HybridTargetsFrame.masks_le
#print axioms CST2.HybridTargetsFrame.masks_visible
#print axioms CST2.HybridTargetsFrame.initialized
#print axioms CST2.HybridTargetsFrame.no_alias
#print axioms CST2.HybridTargetsFrame.no_iv
#print axioms CST2.HybridTargetsFrame.ready
#print axioms CST2.HybridTargetsFrame.expected