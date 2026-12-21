import SetupUnion
import BlockCertified

/-! Appendix D to Appendix B.5. The first setup event of the Block
profile is the actual zero-count violation. The entire finite execution
space factors into all six slope vectors and a residual coordinate.
The other 24 events are allowed to depend on the whole execution. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.BlockEvents
open ProductAverage SetupUnion BlockDistribution BlockMoment WorkNumbers
set_option maxHeartbeats 2300000
set_option maxRecDepth 8200

variable {Ω Z : Type} [Fintype Ω] [Fintype Z] [Nonempty Z]

theorem product {X : Type} [Fintype X] (e : Ω ≃ X × Z) (P : X → Prop) :
    prob (fun w => P (e w).1) = prob P := by
  have he : (univ.filter (fun w => P (e w).1)).image e =
      (univ.filter P) ×ˢ (univ : Finset Z) := by
    ext y
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,mem_univ _⟩
    · intro h
      have hy : P y.1 := (mem_filter.mp (mem_product.mp h).1).2
      exact mem_image.mpr ⟨e.symm y,mem_filter.mpr ⟨mem_univ _,by simpa using hy⟩,
        e.apply_symm_apply y⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ e.injective,card_product,card_univ] at hc
  rw [prob,prob,hc,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul]
  exact mul_div_mul_right _ _ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℚ) < Fintype.card Z).ne'

abbrev Slopes (F J : Type) :=
  (((((J → F) × (J × Bool → F)) × ((J × Bool) × Bool → F)) ×
    (((J × Bool) × Bool) × Bool → F)) ×
    ((((J × Bool) × Bool) × Bool) × Bool → F)) ×
    (((((J × Bool) × Bool) × Bool) × Bool) × Bool → F)

section General
variable {F M J : Type} [Field F] [Fintype F] [Fintype J] [AddCommGroup M]
    [Module F M] (C : M →ₗ[F] (J → F)) (p : ℕ)
    (hc : risk C < 1/(2:ℚ)^165) (e : Ω ≃ Slopes F J × Z)
    (tail : Fin 24 → Ω → Prop) (ht : ∀ i, prob (tail i) ≤ 1/(2:ℚ)^160)

local instance (priority := 2400) equality (X : Type) : DecidableEq X :=
  fun x y => Classical.propDecidable (x = y)

def events : Events Ω (WorkNumbers.block p) where
  first _ w := violates (code C) 36930 (e w).1
  second := tail
  hf _ := (product e (violates (code C) 36930)).trans_le hc.le
  hs := ht

abbrev Clear (v : Slopes F J) := ¬ violates (code C) 36930 v

theorem safe (w : Ω) (h : ¬ SetupUnion.bad (events C p hc e tail ht) w) :
    ¬ violates (code C) 36930 (e w).1 :=
  fun hv => h (.inl ⟨⟨0,show 0 < 1 by decide⟩,hv⟩)

theorem tails (w : Ω) (h : ¬ SetupUnion.bad (events C p hc e tail ht) w) (i : Fin 24) : ¬ tail i w :=
  fun ht' => h (.inr ⟨i,ht'⟩)

end General

variable (F : Type) [Field F] [Fintype F]

def baby [CharP F 2013265921] (card : Fintype.card F = 2013265921^2)
    (e : Ω ≃ Slopes F (Fin 4096) × Z) (tail : Fin 24 → Ω → Prop)
    (ht : ∀ i, prob (tail i) ≤ 1/(2:ℚ)^160) : Events Ω (WorkNumbers.block 2013265921) :=
  events (BlockVandermonde.seed F 2013265921 31) 2013265921
    (BlockCertified.baby F card) e tail ht

def koala [CharP F 2130706433] (card : Fintype.card F = 2130706433^2)
    (e : Ω ≃ Slopes F (Fin 4096) × Z) (tail : Fin 24 → Ω → Prop)
    (ht : ∀ i, prob (tail i) ≤ 1/(2:ℚ)^160) : Events Ω (WorkNumbers.block 2130706433) :=
  events (BlockVandermonde.seed F 2130706433 3) 2130706433
    (BlockCertified.koala F card) e tail ht

theorem baby_safe [CharP F 2013265921] (card : Fintype.card F = 2013265921^2)
    (e : Ω ≃ Slopes F (Fin 4096) × Z) (tail : Fin 24 → Ω → Prop)
    (ht : ∀ i, prob (tail i) ≤ 1/(2:ℚ)^160) (w : Ω)
    (h : ¬ SetupUnion.bad (baby F card e tail ht) w) :
    Clear (BlockVandermonde.seed F 2013265921 31) (e w).1 :=
  safe (BlockVandermonde.seed F 2013265921 31) 2013265921 (BlockCertified.baby F card) e tail ht w h

theorem koala_safe [CharP F 2130706433] (card : Fintype.card F = 2130706433^2)
    (e : Ω ≃ Slopes F (Fin 4096) × Z) (tail : Fin 24 → Ω → Prop)
    (ht : ∀ i, prob (tail i) ≤ 1/(2:ℚ)^160) (w : Ω)
    (h : ¬ SetupUnion.bad (koala F card e tail ht) w) :
    Clear (BlockVandermonde.seed F 2130706433 3) (e w).1 :=
  safe (BlockVandermonde.seed F 2130706433 3) 2130706433 (BlockCertified.koala F card) e tail ht w h

end CST2.BlockEvents
#print axioms CST2.BlockEvents.product
#print axioms CST2.BlockEvents.safe
#print axioms CST2.BlockEvents.tails
#print axioms CST2.BlockEvents.baby_safe
#print axioms CST2.BlockEvents.koala_safe
