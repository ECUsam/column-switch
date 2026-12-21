import OpeningFile

/-! Direct terminal event over decoded records. A failed opening is
witnessed by an actual position, exact setup parse and accepted body.
Authentication covers every visible head symbol and each extra request. -/
open scoped Classical
noncomputable section
namespace CST2.OpeningEvent
open OpeningFile TensorProfile PathOpening GeneratedSetup ConcreteTrace PermPath CheckedLog
set_option maxRecDepth 13800
set_option maxHeartbeats 2900000

variable {U A S B R F L C : Type} [Field F] [Fintype F]
    [Field L] [Algebra F L] [Fintype L] [Fintype C] {a b p : ℕ} {u : Family}
    (d : OpeningFile.Format U A S B R F L C a b p u) (run : Graph → Option (World F u))
    (child : B → Bool → digest) (z : End S B (Graph × U))

def full {x : World F u} (r : Packet S B R F L C a b p u x) : Prop :=
  (∀ j, TreeFreeze.Path z.entries child z.count (r.archive.tree,[]) r.archive.root
      (HeadAuth.route (r.input.addr j)) (r.archive.body j) ∧
    d.decode r.archive.tree (HeadAuth.route (r.input.addr j)) (r.archive.body j) =
      some (.inl (r.input.Y j))) ∧
  (∀ s h v b y, (s,h,v,b,y) ∈ r.tail →
    TreeFreeze.Path z.entries child z.count (s,[]) h v b ∧ d.decode s v b = some (.inr y))

def event : Prop :=
  ∃ x, run z.context.1 = some x ∧ ∃ n : Fin (d.items z.context.2).length,
    ∃ r, d.unpack ((d.items z.context.2).get n) x = some r ∧
      full d child z r ∧ (opening (HeadRead.read r.input)).accept ∧
      ¬success (HeadRead.read r.input)

theorem checks (i : Index d) :
    (∀ s h v b y, asks d i s h v b y →
      TreeFreeze.Path z.entries child z.count (s,[]) h v b ∧ d.decode s v b = some y) ↔
    full d child z (get d i) := by
  constructor
  · intro h
    exact ⟨fun j => h _ _ _ _ (.inl _) (HeadAuth.requested (get d i).archive j),
      fun s r v b y hy => h s r v b (.inr y) hy⟩
  · rintro ⟨hd,tl⟩ s h v b (y|y) hy
    · change HeadAuth.ask (get d i).archive s h v b y at hy
      obtain ⟨j,rfl,rfl,rfl,rfl,rfl⟩ := hy
      exact hd j
    · exact tl s h v b y hy

theorem exact_event :
    failed (reader d run) child z = true ↔ event d run child z := by
  rw [failed,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨hresult,hseed⟩,auth,ha,hbad⟩
    have hf := (checks d child z i).mp auth
    refine ⟨i.seed,hseed,?_⟩
    change i.result = z.context.2 at hresult
    rw [← hresult]
    exact ⟨i.ix,get d i,unpacked d i,hf,ha,hbad⟩
  · rintro ⟨x,hx,n,r,h,auth,ha,hbad⟩
    let i : Index d := ⟨z.context.2,n,x,by simp only [h,Option.isSome_some]⟩
    have he : get d i = r := Option.some.inj ((unpacked d i).symm.trans h)
    refine ⟨i,⟨rfl,hx⟩,(checks d child z i).mpr ?_,?_,?_⟩
    · rw [he]
      exact auth
    · change (opening (HeadRead.read (get d i).input)).accept
      rwa [he]
    · change ¬success (HeadRead.read (get d i).input)
      rwa [he]

theorem no_setup (h : run z.context.1 = none) : ¬event d run child z := by
  rintro ⟨x,hx,_⟩
  rw [h] at hx
  contradiction

end CST2.OpeningEvent
#print axioms CST2.OpeningEvent.checks
#print axioms CST2.OpeningEvent.exact_event
#print axioms CST2.OpeningEvent.no_setup
