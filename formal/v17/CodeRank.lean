import CodeProject

/-! Sections 3.1 and C. Nonzero interleavings have a nonzero scalar
observation. Its zero coordinates contain every simultaneous zero.
On any set with enough rows, a single linear reconstruction works for
all messages, independently of the observed center or the mask. -/
open Module Finset
open scoped Classical
noncomputable section
namespace CST2.CodeRank
open CodeProject
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600

variable {F I J U : Type} [Field F] [Fintype J] [AddCommGroup U] [Module F U]

def rows (D : I → J → F) (U : Type) [AddCommGroup U] [Module F U]
    (S : Finset I) : (J → U) →ₗ[F] (S → U) where
  toFun x i := encode D x i.val
  map_add' x z := by
    funext i
    simp only [Pi.add_apply,encode,smul_add,sum_add_distrib]
  map_smul' c x := by
    funext i
    change encode D (c • x) i.val = c • encode D x i.val
    rw [encode,encode,Finset.smul_sum]
    exact sum_congr rfl fun j _ => smul_comm _ _ _

variable [Fintype I] {D : I → J → F} {Z T L : ℕ}

def zeros (D : I → J → F) (x : J → U) : Finset I :=
  univ.filter fun i => encode D x i = 0

theorem mem_zeros {i : I} {x : J → U} :
    i ∈ zeros D x ↔ encode D x i = 0 := by
  simp only [zeros,mem_filter,mem_univ,true_and]

def scalarZeros (D : I → J → F) (Z : ℕ) : Prop :=
  ∀ x : J → F, x ≠ 0 → (zeros D x).card ≤ Z

/-- Reconstruct by one linear left inverse on the chosen rows. -/
theorem reconstruct (S : Finset I) (h : ∀ x : J → U, x ≠ 0 →
    (zeros D x).card < S.card) :
    ∃ g : (S → U) →ₗ[F] (J → U), g.comp (rows D U S) = LinearMap.id := by
  apply LinearMap.exists_leftInverse_of_injective
  apply eq_bot_iff.mpr
  intro x hx
  change x = 0
  by_contra hn
  have eq : rows D U S x = 0 := LinearMap.mem_ker.mp hx
  apply (h x hn).not_ge
  apply card_le_card
  intro i hi
  exact mem_zeros.mpr (congrFun eq ⟨i,hi⟩)

variable [Fintype F]

/-- A kernel direction yields all q scalar multiples in the same list.
The strict convention allows L = q. -/
theorem zeros_of_list (h : scalarList D T L) (hq : L ≤ Fintype.card F)
    (x : J → F) (hx : x ≠ 0) : (zeros D x).card < T := by
  by_contra! hn
  have hi : Function.Injective (fun c : F => c • x) := by
    intro c d eq
    have he : (c-d) • x = 0 := by rw [sub_smul];exact sub_eq_zero.mpr eq
    exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hx)
  have sub : univ.image (fun c : F => c • x) ⊆
      candidates D (fun _ => True) (0 : I → F) T := by
    intro z hz
    obtain ⟨c,_,rfl⟩ := mem_image.mp hz
    apply mem_candidates.mpr
    refine hn.trans (card_le_card ?_)
    intro i hi
    have eq : encode D (c • x) i = c • encode D x i := by
      rw [encode,encode,Finset.smul_sum]
      refine sum_congr rfl fun j _ => ?_
      change D i j * (c * x j) = c * (D i j * x j)
      exact mul_left_comm _ _ _
    refine mem_hits.mpr ⟨trivial,?_⟩
    rw [eq,mem_zeros.mp hi,smul_zero,Pi.zero_apply]
  have bad := (card_le_card sub).trans_lt (h 0)
  rw [card_image_of_injective _ hi,card_univ] at bad
  exact bad.not_ge hq

theorem rank_of_list (h : scalarList D T L) (hq : L ≤ Fintype.card F)
    (S : Finset I) (hs : T ≤ S.card) :
    ∃ g : (S → F) →ₗ[F] (J → F), g.comp (rows D F S) = LinearMap.id :=
  reconstruct S fun x hx => (zeros_of_list h hq x hx).trans_le hs

variable [FiniteDimensional F U]

theorem witness (x : J → U) (hx : x ≠ 0) :
    ∃ p : U →ₗ[F] F, p ∘ x ≠ (0 : J → F) := by
  have hq : ({x,0} : Finset (J → U)).card.choose 2 < Fintype.card F := by
    rw [card_pair hx,Nat.choose_self]
    exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  obtain ⟨p,hp⟩ := separate (F:=F) _ hq
  refine ⟨p,fun he => hx (hp (by simp) (by simp) ?_)⟩
  change p ∘ x = p ∘ (0 : J → U)
  rw [he]
  funext j
  exact (map_zero p).symm

theorem vector_zeros (h : scalarZeros D Z) (x : J → U) (hx : x ≠ 0) :
    (zeros D x).card ≤ Z := by
  obtain ⟨p,hp⟩ := witness (F:=F) x hx
  refine le_trans (card_le_card ?_) (h (p ∘ x) hp)
  intro i hi
  apply mem_zeros.mpr
  rw [commutes,Function.comp_apply,mem_zeros.mp hi,map_zero]

theorem vector_rank (h : scalarZeros D Z) (S : Finset I) (hs : Z < S.card) :
    ∃ g : (S → U) →ₗ[F] (J → U), g.comp (rows D U S) = LinearMap.id :=
  reconstruct S fun x hx => (vector_zeros h x hx).trans_lt hs

end CST2.CodeRank
#print axioms CST2.CodeRank.mem_zeros
#print axioms CST2.CodeRank.reconstruct
#print axioms CST2.CodeRank.zeros_of_list
#print axioms CST2.CodeRank.rank_of_list
#print axioms CST2.CodeRank.witness
#print axioms CST2.CodeRank.vector_zeros
#print axioms CST2.CodeRank.vector_rank
