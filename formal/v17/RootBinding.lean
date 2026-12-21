import StreamExtraction

/-! One root means one partial table. Two openings may enumerate
its visible addresses differently and use different claim spaces.
Only the public dimensions, table, anchor and scalar are shared. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.RootBinding
open Tensor Lift Coordinates RecordGeometry CST2.Bind Head PathOpening
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800

variable {F K C C' : Type} [Field F] [Field K] [Algebra F K]
  [Fintype K] [Fintype C] [Fintype C'] {a b n : ℕ}
  (G : Fin n → Word Bool b → F) (tab : Fin n → Option (Word Bool a → F))
  (T : ℕ) (z : Word K a × Word K b) (v : K)

def parents (X : MatrixMap F a b) :=
  T ≤ (univ.filter fun i => tab i = some (X (G i))).card ∧ Anchor.key z (embed K X) = v

variable (o : Transcript F K C a b)

def pinned :=
  o.T = T ∧ o.z = z ∧ o.v = v ∧
  ∃ e : Fin o.visible ↪ Fin n, (∀ k, o.D k = G (e k)) ∧
    ∀ i y, tab i = some y ↔ ∃ k, e k = i ∧ o.Y k = y

theorem on_root (h : pinned G tab T z v o) :
    HeadExtract.W o.D o.Y o.T o.z o.v = parents G tab T z v := by
  obtain ⟨ht,hz,hv,e,hg,hy⟩ := h
  funext X
  have hs : (supp o.D o.Y X).map e = univ.filter fun i => tab i = some (X (G i)) := by
    ext i
    simp only [mem_map,mem_filter,mem_univ,true_and,hy]
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact ⟨k,rfl,by rw [← hg]; exact (mem_supp.mp hk).symm⟩
    · rintro ⟨k,rfl,hk⟩
      exact ⟨k,mem_supp.mpr (by rw [hg]; exact hk.symm),rfl⟩
  unfold HeadExtract.W parents
  rw [← hs,card_map,ht,hz,hv]

theorem read (h : pinned G tab T z v o) (hs : success o) :
    ReverseChain.correct (parents G tab T z v) (opening o).reader o.answer (opening o).out := by
  rw [← on_root G tab T z v o h]
  exact hs

theorem common (o' : Transcript F K C' a b)
    (h : pinned G tab T z v o) (h' : pinned G tab T z v o')
    (hs : success o) (hs' : success o') :
    (opening o).out = (opening o').out ∧ ∃ X, parents G tab T z v X ∧
      (opening o).reader X = o.answer ∧ (opening o').reader X = o'.answer :=
  ReverseChain.common (read G tab T z v o h hs) (read G tab T z v o' h' hs')

end CST2.RootBinding
#print axioms CST2.RootBinding.on_root
#print axioms CST2.RootBinding.read
#print axioms CST2.RootBinding.common
