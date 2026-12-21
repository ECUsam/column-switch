import TripleUpper

/-! Dense16. A finite partial center is represented by pairwise
consistent hits, so no arbitrary completion of erased letters is needed.
The check compares both sides after multiplying by L(L-1)(L-2). -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.DenseList
open TripleBalance TripleLines TripleUpper
set_option maxHeartbeats 2800000
set_option maxRecDepth 6700

def gap (L n Z D T : ℕ) : Bool :=
  let a := L*T/n
  let w := L*T%n
  decide (3 ≤ L ∧ Z < T ∧ D ≤ 3*Z ∧ a < L ∧ L*T = a*n + w ∧ w < n ∧
    upper L n Z T D < lower L n a w)

theorem head : gap 2530 65536 18432 39936 32318 = true := by decide +kernel
theorem middle : gap 2530 32768 2432 5120 7800 = true := by decide +kernel
theorem last : gap 2530 8192 304 640 1362 = true := by decide +kernel

variable {X J A : Type} [Fintype J] {L n Z D T : ℕ}

/-- Restrict to L members first. The triple bound is required only for
triples outside the exceptional line through the first two members. -/
theorem list_bound (s : Finset X) (hit : X → Finset J) (word : X → J → A)
    (line : X → X → X → Prop) (hn : Fintype.card J = n)
    (cut : gap L n Z D T = true)
    (hh : ∀ x ∈ s, T ≤ (hit x).card)
    (hc : ∀ x ∈ s, ∀ y ∈ s, ∀ j, j ∈ hit x → j ∈ hit y → word x j = word y j)
    (hp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (equal word x y).card ≤ Z)
    (he : ∀ x y, line x y x ∧ line x y y)
    (hl : ∀ x y, x ≠ y → ∀ u, line x y u → ∀ v, line x y v → u ≠ v →
      ∀ j, word u j = word v j → word x j = word y j)
    (ho : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ z ∈ s, ¬line x y z → total word x y z ≤ D) :
    s.card < L := by
  by_contra! h
  obtain ⟨t,ht,hL⟩ := exists_subset_card_eq h
  let v : t → J → A := fun x => word x.val
  let H : t → Finset J := fun x => hit x.val
  let S : t → t → Finset t := fun x y => univ.filter fun z => line x.val y.val z.val
  have hcard : Fintype.card t = L := (Fintype.card_coe t).trans hL
  have good (x : t) : x.val ∈ s := ht x.property
  have h₁ : ∀ x, T ≤ (H x).card := fun x => hh _ (good x)
  have h₂ : consistent H v := fun x y => hc _ (good x) _ (good y)
  have h₃ : ∀ x y, x ≠ y → (equal v x y).card ≤ Z :=
    fun x y hxy => hp _ (good x) _ (good y) (fun h => hxy (Subtype.ext h))
  have h₄ (x y : t) : x ∈ S x y ∧ y ∈ S x y :=
    ⟨mem_filter.mpr ⟨mem_univ _,(he _ _).1⟩,mem_filter.mpr ⟨mem_univ _,(he _ _).2⟩⟩
  have h₅ : ∀ x y, x ≠ y → ∀ u ∈ S x y, ∀ w ∈ S x y, u ≠ w →
      ∀ j, v u j = v w j → v x j = v y j := by
    intro x y hxy u hu w hw hne
    exact hl x.val y.val (fun h => hxy (Subtype.ext h)) u.val (mem_filter.mp hu).2
      w.val (mem_filter.mp hw).2 (fun h => hne (Subtype.ext h))
  have h₆ : ∀ x y, x ≠ y → ∀ z, z ∉ S x y → total v x y z ≤ D := by
    intro x y hxy z hz
    exact ho _ (good x) _ (good y) (fun h => hxy (Subtype.ext h)) _ (good z)
      (fun h => hz (mem_filter.mpr ⟨mem_univ _,h⟩))
  unfold gap at cut
  dsimp only at cut
  obtain ⟨hL',ht',hd,ha,hw,_,hgap⟩ := of_decide_eq_true cut
  have lo := lower_bound H v (a:=L*T/n) (w:=L*T%n) h₁ h₂ (by omega) (by omega)
    (by rw [hcard,hn]; exact hw)
  have hi := upper_bound v H S h₃ ht' hd h₁ h₂ h₄ h₅ h₆
  have cmp := lo.trans hi
  rw [hcard,hn] at cmp
  exact hgap.not_ge cmp

end CST2.DenseList
#print axioms CST2.DenseList.head
#print axioms CST2.DenseList.middle
#print axioms CST2.DenseList.last
#print axioms CST2.DenseList.list_bound
