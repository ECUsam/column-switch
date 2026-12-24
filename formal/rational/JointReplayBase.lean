import JointSource
import ComposeSum

/-!
Local certificates for replay. A split identifies the residual seeds in a
history with an answer and an unobserved remainder. A permutation exposure
instead identifies the true cell with completions of a partial graph. Both
interfaces are combinatorial and can change at every reached history.
-/
open Finset
open scoped Classical
noncomputable section
namespace RationalSwitch.Joint

variable {X D : Type}

def Split (s : Finset X) (a : X → D) (allowed : Finset D) : Prop :=
  ∃ (Z : Type) (view : s ≃ allowed × Z), ∀ x : s, (view x).1.val = a x.val

theorem Split.flat {s : Finset X} {a : X → D} {allowed : Finset D}
    (h : Split s a allowed) (hs : s.Nonempty) : Flat s a allowed := by
  obtain ⟨Z, e, he⟩ := h
  apply flat_of_symmetric hs
  · intro x hx
    rw [← he ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).1.property
  · intro i _ j hj
    let g := fun x : s => e.symm (⟨j, hj⟩, (e x).2)
    let f := fun x => if hx : x ∈ s then (g ⟨x, hx⟩).val else x
    have val (x : X) (hx : x ∈ s) : f x = (g ⟨x, hx⟩).val := dite_eq_left hx
    apply card_le_card_of_injOn f
    · intro x hx
      have hv := (mem_filter.mp hx).1
      rw [val x hv]
      refine mem_filter.mpr ⟨(g ⟨x, hv⟩).property, ?_⟩
      rw [← he (g ⟨x, hv⟩)]
      simp only [g, Equiv.apply_symm_apply]
    · intro x hx y hy eq
      obtain ⟨hx, hxi⟩ := mem_filter.mp hx
      obtain ⟨hy, hyi⟩ := mem_filter.mp hy
      rw [val x hx, val y hy] at eq
      have hxy : g ⟨x, hx⟩ = g ⟨y, hy⟩ := Subtype.ext eq
      have eqv : (⟨x, hx⟩ : s) = ⟨y, hy⟩ := by
        apply e.injective
        apply Prod.ext
        · exact Subtype.ext ((he ⟨x, hx⟩).trans (hxi.trans (hyi.symm.trans (he ⟨y, hy⟩).symm)))
        · exact (Prod.mk.inj (e.symm.injective hxy)).2
      exact congrArg Subtype.val eqv

theorem Split.occurs {s : Finset X} {a : X → D} {allowed : Finset D}
    (h : Split s a allowed) (hs : s.Nonempty) {d : D} (hd : d ∈ allowed) :
    (fibre s a d).Nonempty := by
  obtain ⟨Z, e, he⟩ := h
  obtain ⟨x, hx⟩ := hs
  let y := e.symm (⟨d, hd⟩, (e ⟨x, hx⟩).2)
  refine ⟨y.val, mem_filter.mpr ⟨y.property, ?_⟩⟩
  rw [← he y]
  simp only [y, Equiv.apply_symm_apply]

def freeQuery (g : Finset (D × D)) (q : D) := q ∉ g.image Prod.fst
def remaining [Fintype D] (g : Finset (D × D)) := univ \ g.image Prod.snd
def exposed (g : Finset (D × D)) : ℚ := (g.image Prod.snd).card

theorem remaining_count [Fintype D] (g : Finset (D × D)) :
    ((remaining g).card : ℚ) = Fintype.card D - exposed g := by
  rw [remaining, exposed, card_sdiff_of_subset (subset_univ _),
    Nat.cast_sub (card_le_card (subset_univ _)), card_univ]

variable {Ω R C Y : Type} [Fintype R] [Fintype C]

/-- For an inverse call the view exposes the inverse permutation and the
edges are reversed. The other coins may be restricted by the public prefix. -/
structure Exposure (Ω R C : Type) [Fintype R] [Fintype C] where
  Z : Type
  view : Ω ≃ Equiv.Perm (R × C) × Z
  other : Set Z
  edges : Finset ((R × C) × (R × C))
  query : R × C
  fresh : freeQuery edges query
  rates : (Fintype.card R : ℚ) = 2^1344
  caps : (Fintype.card C : ℚ) = 2^256

namespace Exposure

variable (e : Exposure Ω R C)

def answer (x : Ω) := (e.view x).1 e.query
def used : ℚ := exposed e.edges
def available : Finset (R × C) := remaining e.edges

def Pinned (s : Finset Ω) : Prop :=
  ∀ x, x ∈ s ↔ (e.view x).2 ∈ e.other ∧ ∀ edge ∈ e.edges, (e.view x).1 edge.1 = edge.2

theorem flat {s : Finset Ω} (hs : s.Nonempty) (pins : e.Pinned s) :
    Flat s e.answer e.available :=
  graphFlat (z := e.query) e.view hs e.other e.edges pins e.fresh

theorem size : (e.available.card : ℚ) = (Fintype.card R : ℚ) * Fintype.card C - e.used := by
  rw [available, used, remaining_count, Fintype.card_prod, Nat.cast_mul]

end Exposure

/-- Rate before capacity. The number of residual seeds can depend on the row. -/
structure RowSplit (u : Finset Y) (b : Y → R × C)
    (available : Finset (R × C)) (blocked : Finset C) : Prop where
  rate : Split u (fun y => (b y).1) univ
  cap : ∀ r, Split (fibre u (fun y => (b y).1) r)
    (fun y => (b y).2) (row available blocked r)

theorem RowSplit.law {u : Finset Y} {b : Y → R × C}
    {available : Finset (R × C)} {blocked : Finset C}
    (h : RowSplit u b available blocked) (hu : u.Nonempty) : RowLaw u b available blocked :=
  rowLaw_of_flat (h.rate.flat hu)
    (fun r => (h.cap r).flat (h.rate.occurs hu (mem_univ r)))

end RationalSwitch.Joint
