import TailLine
import Mathlib.Data.Fintype.BigOperators

/-! An ordered pair of distinct members fixes an affine coordinate
on a six-point line. Four residual scalars encode the entire group.
No enumeration of directions or choice of a center is needed. -/
open Finset Function
open scoped Classical
noncomputable section
namespace CST2.V17Groups
open TailLine TailGroup
set_option maxHeartbeats 2600000

abbrev Groups (F : Type) [Field F] (k : ℕ) :=
  {g : Finset (Fin k → F) // g.card = 6 ∧ TailLine.collinear F g}

abbrev Code (F : Type) (k : ℕ) := (Fin k → F) × (Fin k → F) × (Fin 4 → F)

variable {F : Type} [Field F] {k : ℕ}

def decode (c : Code F k) : Finset (Fin k → F) :=
  insert c.1 (insert c.2.1 (univ.image fun i => c.1 + c.2.2 i • (c.2.1 - c.1)))

theorem encode (g : Groups F k) : ∃ c, decode c = g.val := by
  let e : Fin 6 ≃ g.val :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans g.property.1)).symm
  let f (i : Fin 6) := (e i).val
  have hf (i : Fin 6) : f i ∈ g.val := (e i).property
  have hne : f 1 ≠ f 0 := fun h => (show (1:Fin 6) ≠ 0 by decide)
    (e.injective (Subtype.ext h))
  obtain ⟨u,v,_,inside⟩ := g.property.2
  obtain ⟨a,ha⟩ := inside _ (hf 0)
  obtain ⟨b,hb⟩ := inside _ (hf 1)
  have hba : b-a ≠ 0 := sub_ne_zero.mpr fun h => hne (hb.trans (h ▸ ha.symm))
  have coeff (i : Fin 4) : ∃ t : F, f i.succ.succ = f 0 + t • (f 1 - f 0) := by
    obtain ⟨c,hc⟩ := inside _ (hf i.succ.succ)
    refine ⟨(c-a)/(b-a),?_⟩
    rw [hc,ha,hb,add_sub_add_left_eq_sub,← sub_smul,smul_smul,div_mul_cancel₀ _ hba,
      sub_smul,add_assoc,add_sub_cancel]
  choose t ht using coeff
  refine ⟨(f 0,f 1,t),?_⟩
  unfold decode
  dsimp only
  apply Subset.antisymm
  · intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact hf _
    rcases mem_insert.mp hx with rfl|hx
    · exact hf _
    obtain ⟨i,_,h⟩ := mem_image.mp hx
    rw [← h,← ht]
    exact hf _
  · intro x hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    have he : f i = x := congrArg Subtype.val hi
    rw [← he]
    cases i using Fin.cases
    · exact mem_insert_self ..
    case succ i =>
      apply mem_insert_of_mem
      cases i using Fin.cases
      · exact mem_insert_self ..
      case succ i =>
        exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,(ht i).symm⟩)

theorem size (F : Type) [Field F] [Fintype F] (k : ℕ) :
    Fintype.card (Groups F k) ≤ (Fintype.card F)^(2*k+4) := by
  choose c hc using (encode (F:=F) (k:=k))
  have hin : Injective c := by
    intro x y h
    exact Subtype.ext ((hc x).symm.trans ((congrArg decode h).trans (hc y)))
  refine (Fintype.card_le_of_injective c hin).trans_eq ?_
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,two_mul,pow_add,mul_assoc]

variable [Fintype F]

theorem exists_group (hk : 0 < k) (hq : 6 ≤ Fintype.card F) : Nonempty (Groups F k) := by
  obtain ⟨a⟩ : Nonempty (Fin 6 ↪ F) :=
    Embedding.nonempty_of_card_le ((Fintype.card_fin _).le.trans hq)
  let f (i : Fin 6) : Fin k → F := fun _ => a i
  have hi : Injective f := fun _ _ h => a.injective (congrFun h ⟨0,hk⟩)
  refine ⟨univ.image f,?_,0,fun _ => 1,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · exact fun h => one_ne_zero (congrFun h ⟨0,hk⟩)
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨a i,by funext j; simp [f]⟩

theorem collect {G : Finset (Finset (Fin k → F))}
    (h : packing (collinear F) 6 univ G) :
    ∃ U : Finset (Groups F k), U.card = G.card ∧ U.image Subtype.val = G ∧
      (∀ g ∈ U, ∀ f ∈ U, g ≠ f → Disjoint g.val f.val) := by
  let f (g : G) : Groups F k := ⟨g.val,(h.1 g.val g.property).2⟩
  have hi : Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : Groups F k => z.val) e)
  let U := G.attach.image f
  have he : U.image Subtype.val = G := by
    rw [show U = G.attach.image f from rfl,image_image]
    exact attach_image_val
  refine ⟨U,?_,he,?_⟩
  · exact (card_image_of_injective _ hi).trans card_attach
  · intro g hg q hq hne
    have mem (u : Groups F k) (hu : u ∈ U) : u.val ∈ G := he ▸ mem_image_of_mem Subtype.val hu
    exact h.2 _ (mem g hg) _ (mem q hq) (fun e => hne (Subtype.ext e))

end CST2.V17Groups
