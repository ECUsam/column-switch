import TailCluster
import CodeSimultaneous

/-! Exact costs and strict list lengths in the two tail tables.
For a disabled plane phase a size-one dummy group with an empty
predicate contributes zero. All six inequalities use natural numbers. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.TailTables
open TailCluster CodeProject CodeRank CodeSimultaneous
set_option maxHeartbeats 2300000
set_option maxRecDepth 4500

def gold1 : Params := ⟨8192,4470,2048,6,64,26802,1,1,0,0,0,2426⟩
def gold2 : Params := ⟨1024,581,32768,7,256,3682,15,128,6590,1318,545,36458⟩
def gold3 : Params := ⟨128,78,262144,10,512,578,38,256,1149,278,71,276944⟩
def pack1 : Params := ⟨8192,4486,2048,6,64,26722,1,1,0,0,0,2426⟩
def pack2 : Params := ⟨1024,585,32768,7,256,3658,15,128,6521,1331,546,36458⟩
def pack3 : Params := ⟨160,79,2800,6,160,565,1,1,0,0,0,3754⟩

def checked (p : Params) : Prop :=
  Valid p ∧ p.Z < p.T ∧ p.L.choose 2 < 2013265921^2

theorem numbers : checked gold1 ∧ checked gold2 ∧ checked gold3 ∧
    checked pack1 ∧ checked pack2 ∧ checked pack3 := by
  simp only [checked,Nat.choose_two_right]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals first | decide +kernel | (constructor <;> decide +kernel)

variable {I J F : Type} [Field F] [Fintype F] [Fintype I] [Fintype J]
  {D : I → J → F} {p : Params}

def evidence (D : I → J → F) (p : Params) : Prop :=
  ∀ y : I → F, ∃ P Q, Checked p (hits D (fun _ => True) y)
    (candidates D (fun _ => True) y p.T) P Q

theorem scalar (ok : Valid p) (h : evidence D p) : scalarList D p.T p.L := by
  intro y
  obtain ⟨P,Q,hc⟩ := h y
  exact bound ok (fun _ hx => mem_candidates.mp hx) hc

theorem all_widths (K C : Type) [Field K] [Algebra F K] [Fintype K] [Fintype C]
    (ok : checked p) (hq : 2013265921^2 ≤ Fintype.card F)
    (hz : scalarZeros D p.Z) (h : evidence D p) :
    bounds D (C → K) p.Z p.T p.L :=
  CodeSimultaneous.extension K C hz (scalar ok.1 h) (ok.2.2.trans_le hq)

theorem visible {A : Type} [Fintype A] (ok : checked p) (h : evidence D p)
    (e : A ↪ I) : ListBound F (D ∘ e) p.T (p.L-1) :=
  CodeBridge.restrict (CodeBridge.list_tight (scalar ok.1 h)) e

end CST2.TailTables
#print axioms CST2.TailTables.numbers
#print axioms CST2.TailTables.scalar
#print axioms CST2.TailTables.all_widths
#print axioms CST2.TailTables.visible
