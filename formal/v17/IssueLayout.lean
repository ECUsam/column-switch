import IssueClaim

/-! Restrict an injective key assignment to either slice of the actual
request list, or to the five coordinates of a switch. Conversely,
distinct receipt keys on a list give an assignment to the projected tests. -/
namespace CST2.IssueLayout
open FlowNeedBase IssueClaim
set_option maxHeartbeats 900000
set_option maxRecDepth 7500
universe u

variable {J : Type} {Q : Supply J} {xs ys : List Test}

theorem restrict (h : Covered Q ys) (pos : Fin xs.length → Fin ys.length)
    (inj : Function.Injective pos) (atPos : ∀ i, ys.get (pos i) = xs.get i) :
    Covered Q xs := by
  obtain ⟨keys,ok⟩ := h
  refine ⟨⟨fun i => keys (pos i),keys.injective.comp inj⟩,fun i => ?_⟩
  rw [← atPos i]
  exact ok (pos i)

theorem append (h : Covered Q (xs ++ ys)) : Covered Q xs ∧ Covered Q ys := by
  let left : Fin xs.length → Fin (xs ++ ys).length :=
    fun i => ⟨i.val,by rw [List.length_append]; omega⟩
  let right : Fin ys.length → Fin (xs ++ ys).length :=
    fun i => ⟨i.val + xs.length,by rw [List.length_append]; omega⟩
  constructor
  · refine restrict h left ?_ ?_
    · intro i j e
      have hv := congrArg Fin.val e
      exact Fin.ext hv
    · exact fun i => (List.getElem_append_left' i.isLt ys).symm
  · refine restrict h right ?_ ?_
    · exact fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    · exact fun i => (List.getElem_append_right' xs i.isLt).symm

theorem five (f : Fin 5 → Test) (h : Covered Q (List.ofFn f)) :
    ∃ keys : Fin 5 ↪ J, ∀ i, Holds Q (keys i) (f i) := by
  obtain ⟨keys,ok⟩ := h
  let pos := Fin.cast (show 5 = (List.ofFn f).length by simp)
  refine ⟨⟨fun i => keys (pos i),keys.injective.comp (Fin.cast_injective _)⟩,fun i => ?_⟩
  have a := ok (pos i)
  rw [List.get_ofFn] at a
  exact a

theorem cover {I : Type u} (L : List I) (key : I → J) (test : I → Test)
    {Q : Supply J} (uniq : (L.map key).Nodup)
    (all : ∀ r ∈ L, Holds Q (key r) (test r)) : Covered Q (L.map test) := by
  let pos := Fin.cast (show (L.map test).length = (L.map key).length by simp)
  have inj := List.nodup_iff_injective_get.mp uniq
  refine ⟨⟨fun i => (L.map key).get (pos i),inj.comp (Fin.cast_injective _)⟩,fun i => ?_⟩
  have h : i.val < L.length := by simpa using i.isLt
  have a := all L[i.val] (List.getElem_mem h)
  change Holds Q ((L.map key).get (pos i)) ((L.map test).get i)
  rw [List.get_eq_getElem,List.get_eq_getElem,List.getElem_map,List.getElem_map]
  exact a
end CST2.IssueLayout
#print axioms CST2.IssueLayout.restrict
#print axioms CST2.IssueLayout.append
#print axioms CST2.IssueLayout.five
#print axioms CST2.IssueLayout.cover
