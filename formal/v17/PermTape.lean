import PermCells
import Mathlib.Data.Fintype.Pi

/-! Finite-coordinate generation of a simulated draw. The sample
space need only split locally into a coordinate and a residual tape.
Reachable forward draws use a separate capacity alphabet in each row.
No relative frequency or model probability is a constructor argument. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermTape
open OnlineCells PermLog PermOnline PermDraw
set_option maxHeartbeats 2000000
set_option maxRecDepth 4600

variable {Ω A B : Type} {s : Finset Ω} {Z : Finset A}

structure Roll (s : Finset Ω) (Z : Finset A) where
  Tail : Type
  fin : Fintype Tail
  e : s ≃ Z × Tail
  u : Ω → A
  read : ∀ w : s, u w.val = (e w).1.val

def roll [Fintype B] (e : s ≃ Z × B) (fallback : A) : Roll s Z where
  Tail := B
  fin := inferInstance
  e := e
  u w := if h : w ∈ s then (e ⟨w,h⟩).1.val else fallback
  read w := dite_eq_left w.property

/-- Fixing the value of a coordinate leaves precisely the residual tape. -/
def fiber (q : Roll s Z) {a : A} (ha : a ∈ Z) : (child s q.u a) ≃ q.Tail where
  toFun w := (q.e ⟨w.val,(mem_filter.mp w.property).1⟩).2
  invFun v := ⟨(q.e.symm (⟨a,ha⟩,v)).val, by
    apply mem_filter.mpr
    refine ⟨(q.e.symm _).property,?_⟩
    rw [q.read,Equiv.apply_symm_apply]⟩
  left_inv w := by
    let z : s := ⟨w.val,(mem_filter.mp w.property).1⟩
    have hz : (⟨a,ha⟩ : Z) = (q.e z).1 := by
      exact Subtype.ext ((mem_filter.mp w.property).2.symm.trans (q.read z))
    apply Subtype.ext
    change (q.e.symm (⟨a,ha⟩,(q.e z).2)).val = z.val
    rw [hz,Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv v := by
    change (q.e (q.e.symm (⟨a,ha⟩,v))).2 = v
    rw [Equiv.apply_symm_apply]

theorem uniform (q : Roll s Z) (a : A) :
    ((child s q.u a).card : ℚ) = s.card * (if a ∈ Z then 1 / (Z.card:ℚ) else 0) := by
  by_cases ha : a ∈ Z
  · let _ := q.fin
    have h₁ := Fintype.card_congr q.e
    have h₂ := Fintype.card_congr (fiber q ha)
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe] at h₁
    rw [Fintype.card_coe] at h₂
    have hp : (0 : ℚ) < Z.card := Nat.cast_pos.mpr (card_pos.mpr ⟨a,ha⟩)
    rw [ite_eq_left ha,h₁,h₂,Nat.cast_mul,mul_comm (Z.card:ℚ),mul_assoc,
      ← mul_div_assoc,mul_one,div_self hp.ne',mul_one]
  · have he : child s q.u a = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hs,eq⟩ := mem_filter.mp hw
      exact ha (((q.read ⟨w,hs⟩).symm.trans eq) ▸ (q.e ⟨w,hs⟩).1.property)
    rw [he,card_empty,Nat.cast_zero,ite_eq_right ha,mul_zero]

variable {R D : Type} [Fintype R] [Fintype D]
  {used : Finset (R × D)} {ban : Finset D}

structure Rows (s : Finset Ω) (used : Finset (R × D)) (ban : Finset D) where
  rate : Roll s (univ : Finset R)
  cap : ∀ r, Roll (child s rate.u r) (allowed used ban r)

def answer (q : Rows s used ban) (w : Ω) : R × D :=
  (q.rate.u w,(q.cap (q.rate.u w)).u w)

theorem nested (q : Rows s used ban) (r : R) (v : D) :
    child s (answer q) (r,v) = child (child s q.rate.u r) (q.cap r).u v := by
  ext w
  simp only [child,mem_filter,answer,Prod.mk.injEq]
  by_cases h : q.rate.u w = r
  · subst r
    simp
  · simp [h]

theorem balanced (q : Rows s used ban) (x : R × D) :
    ((child s (answer q) x).card : ℚ) = s.card * sim used ban x := by
  obtain ⟨r,v⟩ := x
  rw [nested,uniform,uniform,ite_eq_left (mem_univ r),card_univ]
  unfold sim
  by_cases h : v ∈ allowed used ban r
  · simp only [h,ite_true,mul_assoc,one_div,mul_inv]
  · simp [h]

variable [Zero R] [Zero D] {mix : R → R ≃ R} {G : Log R D} {t : ℕ}

/-- A single product tape stores one rate and a capacity for each possible
rate. Only the selected capacity is read. All unselected coordinates
and the arbitrary additional factor B remain in the residual tape. -/
def product [Fintype B]
    (e : s ≃ ↥(univ : Finset R) × ((∀ r, ↥(allowed used ban r)) × B)) :
    Rows s used ban where
  rate := roll e 0
  cap r := roll (((fiber (roll e 0) (mem_univ r)).trans
    (Equiv.prodCongr (Equiv.piSplitAt r (fun j => ↥(allowed used ban j)))
      (Equiv.refl B))).trans (Equiv.prodAssoc _ _ _)) 0

variable (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
  (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)

theorem forward_live {x : R × D} (live : Reach mix G x.2)
    (q : Rows s (G.image Prod.snd) (F mix G)) :
    splitLaw s (answer q) (forward hr hd hp ht hg x).model := by
  intro y
  simp only [forward,kernel,ite_eq_left live]
  exact balanced q y

theorem inverse_draw (q : Rows s (G.image Prod.fst) (F mix G)) :
    splitLaw s (answer q) (backward hr hd hp ht hg).model := by
  intro x
  simp only [backward,kernel,ite_true]
  exact balanced q x

theorem remote {x : R × D} (dead : ¬ Reach mix G x.2)
    (q : Roll s (unused (G.image Prod.snd))) :
    splitLaw s q.u (forward hr hd hp ht hg x).model := by
  intro y
  simp only [forward,kernel,ite_eq_right dead]
  rw [uniform,real]
  by_cases hy : y ∈ unused (G.image Prod.snd) <;> simp only [hy,ite_true,ite_false]

/-- The inverse draw may use one rectangular coordinate instead of
storing a capacity for each rate. All old input capacities are forbidden. -/
theorem inverse_rect (q : Roll s ((univ : Finset R) ×ˢ (univ \ F mix G))) :
    splitLaw s q.u (backward hr hd hp ht hg).model := by
  intro x
  rw [uniform,backward_mass hr hd hp ht hg]
  simp only [mem_product,mem_sdiff,mem_univ,true_and,card_product,card_univ,Nat.cast_mul]

end CST2.PermTape
#print axioms CST2.PermTape.uniform
#print axioms CST2.PermTape.nested
#print axioms CST2.PermTape.balanced
#print axioms CST2.PermTape.forward_live
#print axioms CST2.PermTape.inverse_draw
#print axioms CST2.PermTape.remote
#print axioms CST2.PermTape.inverse_rect
