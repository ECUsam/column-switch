import V17PathSort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Enumerate labelled subsets by choosing their row addresses and
then exactly one positive count per selected address. No ordering
factor and no charge for specifying unused labels are needed. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Path
set_option maxHeartbeats 1200000
variable {n m : ℕ}

def canonical (r : Finset (Fin n)) (f : r → Fin m) : List (Step n m) :=
  (univ.image (fun i : r => (i.val, f i))).sort order

def paths (n m v : ℕ) : Finset (List (Step n m)) :=
  (univ.powersetCard v).biUnion (fun r : Finset (Fin n) => univ.image (canonical (m:=m) r))

theorem count (n m v : ℕ) : (paths n m v).card ≤ n.choose v * m^v := by
  unfold paths
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _r ∈ (univ : Finset (Fin n)).powersetCard v, m^v := by
      refine sum_le_sum fun r hr => card_image_le.trans ?_
      rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,
        (mem_powersetCard.mp hr).2]
    _ = _ := by rw [sum_const,card_powersetCard,card_univ,Fintype.card_fin,smul_eq_mul]

theorem belongs (l : List (Step n m)) (hn : (l.map Prod.fst).Nodup) (hs : l.Pairwise before) :
    l ∈ paths n m l.length := by
  let r := (l.map Prod.fst).toFinset
  have hc : r.card = l.length := by rw [List.toFinset_card_of_nodup hn,List.length_map]
  have ex : ∀ i : r, ∃ z ∈ l, z.1 = i.val :=
    fun i => List.mem_map.mp (List.mem_toFinset.mp i.property)
  choose z hz he using ex
  let f : r → Fin m := fun i => (z i).2
  have eq : (univ.image (fun i : r => (i.val, f i))) = l.toFinset := by
    ext a
    rw [mem_image,List.mem_toFinset]
    constructor
    · rintro ⟨i,_,rfl⟩
      have e : (i.val,f i) = z i := Prod.ext (he i).symm rfl
      rw [e]
      exact hz i
    · intro h
      let i : r := ⟨a.1,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,h,rfl⟩)⟩
      have e : z i = a := List.inj_on_of_nodup_map hn (hz i) h (he i)
      have hh : (z i).2 = a.2 := congrArg Prod.snd e
      exact ⟨i,mem_univ i,Prod.ext rfl hh⟩
  refine mem_biUnion.mpr ⟨r,mem_powersetCard.mpr ⟨subset_univ _,hc⟩,
    mem_image.mpr ⟨f,mem_univ f,?_⟩⟩
  unfold canonical
  rw [eq]
  exact (List.toFinset_sort order (List.Nodup.of_map _ hn)).mpr
    (hs.imp fun h => ⟨h.1,fun e => (h.2 e).le⟩)

end CST2.V17Path
