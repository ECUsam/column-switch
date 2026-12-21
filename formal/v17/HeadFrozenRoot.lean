import HeadFrozen

/-! Binding partial openings on the complete frozen table. Authentication
only gives inclusion for a partial view. To deduce uniqueness for the
whole root, apply the anchor condition to all decoded positions, not to
the smaller set used by either opening. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.HeadFrozenRoot
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head
open PathOpening HeadFrozen
set_option maxHeartbeats 3200000
set_option maxRecDepth 9600

variable {S B F L C : Type} [DecidableEq S] [Field F] [Field L] [Algebra F L]
  {a b M T : ℕ} (s : Source S B F a M) {G : Fin 65536 → Fin 16384 → F}

/-- This equality is independent of any transcript and of its tail. -/
theorem enumerated (G : Fin 65536 → Fin 16384 → F) (width : 2^b ≤ 16384)
    (T : ℕ) (z : Word L a × Word L b) (v : L) :
    RootBinding.parents (fun j => HeadRead.project F width (G j)) (tab s) T z v =
      HeadExtract.W (HeadRead.selected G width (addr s)) (Y s) T z v := by
  funext X
  have hs : (supp (HeadRead.selected G width (addr s)) (Y s) X).map (addr s) =
      univ.filter (fun i => tab s i = some (X (HeadRead.project F width (G i)))) := by
    ext i
    simp only [mem_map,mem_filter,mem_univ,true_and,exact_table]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k,rfl,(mem_supp.mp hk).symm⟩
    · rintro ⟨k,rfl,hk⟩
      exact ⟨k,mem_supp.mpr hk.symm,rfl⟩
  unfold RootBinding.parents HeadExtract.W
  rw [← hs,card_map]

variable [Fintype L] [Fintype C] {r : HeadRead.Input F L C a b G T}
  (p : HeadAuth.Archive S B r)

def verified : Prop :=
  p.tree = s.tree ∧ p.root = s.root ∧ HeadAuth.authenticated p s.log s.slot s.decode

theorem inclusion (ok : ¬TreeFreeze.Bad s.log s.slot s.birth) (h : verified s p)
    (X : MatrixMap F a b)
    (hx : HeadExtract.W (HeadRead.selected G r.width r.addr) r.Y T r.z r.v X) :
    RootBinding.parents (fun j => HeadRead.project F r.width (G j)) (tab s) T r.z r.v X := by
  refine ⟨le_trans hx.1 ?_,hx.2⟩
  rw [← card_map (f := r.addr)]
  apply card_le_card
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  have ht := HeadAuth.agree p s.log s.slot s.decode s.birth ok h.2.2 i
  unfold HeadAuth.table at ht
  rw [h.1,h.2.1] at ht
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  exact ht.trans (congrArg some (mem_supp.mp hi).symm)

variable [Fintype F]

def good (r : HeadRead.Input F L C a b G T) : Prop :=
  Valid L (HeadRead.selected G r.width (addr s)) (Y s) T (7*2^53) r.z

theorem whole (ok : ¬TreeFreeze.Bad s.log s.slot s.birth) (h : verified s p)
    (hz : good s r) (hs : success (HeadRead.read r)) :
    ReverseChain.correct
      (RootBinding.parents (fun j => HeadRead.project F r.width (G j)) (tab s) T r.z r.v)
      (opening (HeadRead.read r)).reader r.answer (opening (HeadRead.read r)).out := by
  obtain ⟨X,hout,hX,_,hval⟩ := hs
  have hf := inclusion s p ok h X hX
  rw [enumerated s G r.width T r.z r.v] at hf ⊢
  exact ⟨X,hout,hf,fun Z hZ => HeadExtract.unique hz hZ hf,hval⟩

theorem common {C' : Type} [Fintype C'] {r' : HeadRead.Input F L C' a b G T}
    (p' : HeadAuth.Archive S B r')
    (ok : ¬TreeFreeze.Bad s.log s.slot s.birth) (h : verified s p) (h' : verified s p')
    (hz : good s r) (sameZ : r'.z = r.z) (sameV : r'.v = r.v)
    (hs : success (HeadRead.read r)) (hs' : success (HeadRead.read r')) :
    (opening (HeadRead.read r)).out = (opening (HeadRead.read r')).out ∧
      ∃ X, RootBinding.parents (fun j => HeadRead.project F r.width (G j)) (tab s) T r.z r.v X ∧
        (opening (HeadRead.read r)).reader X = r.answer ∧
        (opening (HeadRead.read r')).reader X = r'.answer := by
  have hz' : good s r' := by unfold good; rw [sameZ]; exact hz
  have hh := whole s p' ok h' hz' hs'
  rw [sameZ,sameV] at hh
  exact ReverseChain.common (whole s p ok h hz hs) hh

end CST2.HeadFrozenRoot
#print axioms CST2.HeadFrozenRoot.enumerated
#print axioms CST2.HeadFrozenRoot.inclusion
#print axioms CST2.HeadFrozenRoot.whole
#print axioms CST2.HeadFrozenRoot.common
