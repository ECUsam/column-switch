import PermTape

/-! Existence of a nonempty finite index tape for each simulated fresh
query. Coordinates are a mathematical sample space, not a claim that any
prover allocates this product. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.PermCoordinates
open OnlineCells PermLog PermOnline PermDraw PermTape
set_option maxHeartbeats 2100000
set_option maxRecDepth 5000

def enumerate (A : Type) [Fintype A] :
    ↥(univ : Finset (Fin (Fintype.card A))) ≃ A where
  toFun i := (Fintype.equivFin A).symm i.val
  invFun a := ⟨Fintype.equivFin A a,mem_univ _⟩
  left_inv _ := Subtype.ext ((Fintype.equivFin A).apply_symm_apply _)
  right_inv _ := (Fintype.equivFin A).symm_apply_apply _

def Sampled {A : Type} [Fintype A] (law : OnlineLoss.Law A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ draw : Fin n → A, splitLaw univ draw law

variable {R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {mix : R → R ≃ R} {G : Log R D} {t : ℕ}
  (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
  (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)

theorem sample_forward (x : R × D) :
    Sampled (forward hr hd hp ht hg x).model := by
  have hv := valid hr hd hp ht hg (right_card mix hg)
  by_cases live : Reach mix G x.2
  · let T := ↥(univ : Finset R) ×
      ((∀ r, ↥(allowed (G.image Prod.snd) (F mix G) r)) × Unit)
    have hn : Nonempty T := by
      have pick : ∀ r, (allowed (G.image Prod.snd) (F mix G) r).Nonempty :=
        fun r => card_pos.mp (row_bounds hv r).1
      choose v h using pick
      exact ⟨⟨0,mem_univ _⟩,(fun r => ⟨v r,h r⟩),()⟩
    let q := product (enumerate T)
    exact ⟨Fintype.card T,Fintype.card_pos_iff.mpr hn,answer q,
      forward_live hr hd hp ht hg live q⟩
  · let T := ↥(unused (G.image Prod.snd)) × Unit
    obtain ⟨v,hv'⟩ := card_pos.mp ((Nat.cast_pos (α:=ℚ)).mp (unused_pos hv))
    have hn : Nonempty T := ⟨⟨v,hv'⟩,()⟩
    let q := roll (enumerate T) (0 : R × D)
    exact ⟨Fintype.card T,Fintype.card_pos_iff.mpr hn,q.u,
      remote hr hd hp ht hg live q⟩

theorem sample_inverse : Sampled (backward hr hd hp ht hg).model := by
  have hv := valid hr hd hp ht hg (left_card mix hg)
  obtain ⟨v,hv'⟩ := card_pos.mp (row_bounds hv 0).1
  have ok := ((mem_allowed _ _ ((0:R),v)).mp hv').1
  let T := ↥((univ : Finset R) ×ˢ (univ \ F mix G)) × Unit
  have hn : Nonempty T := ⟨⟨(0,v),mem_product.mpr
    ⟨mem_univ _,mem_sdiff.mpr ⟨mem_univ _,ok⟩⟩⟩,()⟩
  let q := roll (enumerate T) (0 : R × D)
  exact ⟨Fintype.card T,Fintype.card_pos_iff.mpr hn,q.u,
    inverse_rect hr hd hp ht hg q⟩

end CST2.PermCoordinates
#print axioms CST2.PermCoordinates.sample_forward
#print axioms CST2.PermCoordinates.sample_inverse
