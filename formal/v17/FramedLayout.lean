import FramedProfile

/-! Product refinements of a concrete framed execution. The extra
factor does not affect the graph or output. One may read the context
from the simulated record and compare just the ordered rows and graph.
A second construction derives the refinement from counts of these
joint records, without postulating an alignment of individual samples. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.FramedLayout
open ConcreteTrace WorkNumbers FramedKey PermPath LedgerView CheckedLog RawProfile
open StreamFramed FramedProfile
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200

variable {X Y₀ Z T : Type} [Fintype X] [Fintype Z]

def project (e : X ≃ Y₀ × Z) (w : X) := (e w).1

def fiber (e : X ≃ Y₀ × Z) (y : Y₀) :
    ↥(univ.filter (fun w => project e w = y)) ≃ Z where
  toFun w := (e w.val).2
  invFun z := ⟨e.symm (y,z),mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst (e.apply_symm_apply (y,z))⟩⟩
  left_inv w := by
    have h : (e w.val).1 = y := (mem_filter.mp w.property).2
    exact Subtype.ext ((congrArg e.symm (congrArg (fun a => (a,(e w.val).2)) h.symm)).trans
      (e.symm_apply_apply _))
  right_inv z := congrArg Prod.snd (e.apply_symm_apply _)

theorem regular (e : X ≃ Y₀ × Z) :
    StreamPull.Regular (project e) (Fintype.card Z) := by
  intro a
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (fiber e a)

omit [Fintype X] [Fintype Z] in
theorem onto [Nonempty Z] (e : X ≃ Y₀ × Z) : Function.Surjective (project e) :=
  fun y => ⟨e.symm (y,Classical.arbitrary Z),congrArg Prod.fst (e.apply_symm_apply _)⟩

theorem align [Fintype Y₀] (x : X → T) (y : Y₀ → T)
    (counts : ∀ a, Fintype.card {w // x w = a} =
      Fintype.card {v // y v = a} * Fintype.card Z) :
    ∃ e : X ≃ Y₀ × Z, ∀ w, x w = y (project e w) := by
  let f (a : T) : {w // x w = a} ≃ {v // y v = a} × Z :=
    Fintype.equivOfCardEq (by rw [Fintype.card_prod,counts])
  let g : (Σ a, {v // y v = a} × Z) ≃ Y₀ × Z :=
    { toFun := fun p => (p.2.1.val,p.2.2)
      invFun := fun p => ⟨y p.1,⟨p.1,rfl⟩,p.2⟩
      left_inv := by rintro ⟨a,⟨v,rfl⟩,z⟩; rfl
      right_inv := fun _ => rfl }
  refine ⟨((Equiv.sigmaFiberEquiv x).symm.trans (Equiv.sigmaCongrRight f)).trans g,?_⟩
  intro w
  exact (f (x w) ⟨w,rfl⟩).1.property.symm

variable {J S B H P U : Type} [DecidableEq J] {Y : J → Type}
  {t : ℕ} {r : Profile} {M : FreshOrder.Machine Y H} {s : H} {D : GatePath.Codec P Y}
  [∀ j, Fintype (Y j)] [Fintype J]
  (A : Ledger M s D r t S B) {c : Experiment S B U} (law : Sampled A.l t c)

def refineLayout (context : executions Y → U) (e : executions Y ≃ Sample A.l t law.n × Z)
    (result : ∀ w, finish A context w = law.out (project e w))
    (edges : ∀ w, A.graph w = law.graph (project e w)) :
    Layout A context law where
  pick := project e
  copies := Fintype.card Z
  balance := regular e
  result := result
  edges := edges

def contextOf (e : executions Y ≃ Sample A.l t law.n × Z) (w : executions Y) : U :=
  (law.out (project e w)).context

theorem equal_end (x y : End S B U) (hc : x.context = y.context)
    (hl : List.ofFn x.entries = List.ofFn y.entries) : x = y := by
  obtain ⟨u,m,f⟩ := x
  obtain ⟨v,n,g⟩ := y
  change u = v at hc
  change List.ofFn f = List.ofFn g at hl
  have h : m = n := by simpa using congrArg List.length hl
  subst n
  rw [hc,List.ofFn_inj.mp hl]

def decoded (e : executions Y ≃ Sample A.l t law.n × Z)
    (rows : ∀ w, List.ofFn (lines A w) = List.ofFn (law.out (project e w)).entries)
    (edges : ∀ w, A.graph w = law.graph (project e w)) :
    Layout A (contextOf A law e) law :=
  refineLayout A law _ e (fun w => equal_end _ _ rfl (rows w)) edges

def logRows (w : executions Y) := (List.ofFn (lines A w),A.graph w)

def sampleRows (v : Sample A.l t law.n) := (List.ofFn (law.out v).entries,law.graph v)

theorem by_counts (Z : Type) [Fintype Z]
    (counts : ∀ a, Fintype.card {w // logRows A w = a} =
      Fintype.card {v // sampleRows A law v = a} * Fintype.card Z) :
    ∃ context : executions Y → U, Nonempty (Layout A context law) := by
  obtain ⟨e,h⟩ := align (Z:=Z) (logRows A) (sampleRows A law) counts
  exact ⟨_,⟨decoded A law e (fun w => congrArg Prod.fst (h w))
    (fun w => congrArg Prod.snd (h w))⟩⟩

end CST2.FramedLayout
#print axioms CST2.FramedLayout.regular
#print axioms CST2.FramedLayout.onto
#print axioms CST2.FramedLayout.align
#print axioms CST2.FramedLayout.equal_end
#print axioms CST2.FramedLayout.by_counts
