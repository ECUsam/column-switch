import OnlineMenu
import OnlineRun

/-! Outputs are entries in an append-only file. The syntax of an item
refers to previously returned replies, never to acceptance or extraction.
An unrestricted proposer has a checked interpretation. On conforming
proposals, the two files agree at every history, even before termination. -/
open scoped Classical
noncomputable section
namespace CST2.OnlineFile
open FramedKey JointCodec FlowOwner FlowCore PhaseKeys GateReceipt
open IssueCall FlowSupplyLog IssueClaim ConcreteTrace OnlineAsk OnlineMenu
open TensorProfile GeneratedSetup JointSpace JointProgram FlowSupplyReplay
set_option maxHeartbeats 6200000
set_option maxRecDepth 22000

variable {P R D I S B Z F L C : Type} {l : Label} {t n m p : ℕ}
    {labels : GateTape.Labels P (Ordinary R t)} {u : Family}
    {stage : P → StageId (profile u p)}
    [Field F] [Fintype F] [Field L] [Algebra F L] [Fintype L] [Fintype C]
    (ops : D → Ask l labels stage)
    (fit : ∀ j, (PadKey.padded l (labels.gate j)).length ≤ t)
    (menu : I → Entry l labels u p stage S B Z F L C n m)

def matchesAt (h : Log ops) (i : I) : Prop :=
  ∀ c ∈ (menu i).probes.flatMap (IssueGate.expand fit), noted ops h c

theorem extend {h : Log ops} {i : I} (ok : matchesAt ops fit menu h i) (e : Event ops) :
    matchesAt ops fit menu (e::h) i := fun c hc => prior _ _ (ok c hc)

theorem empty (i : I) : ¬matchesAt ops fit menu [] i := by
  intro ok
  have sz := congrArg List.length (menu i).order
  rw [List.length_map,IssueRaw.count] at sz
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _
    (show (menu i).probes ≠ [] by intro e; rw [e,List.length_nil] at sz; omega)
  exact ok _ (List.mem_flatMap.mpr ⟨v,hv,IssueGate.mem fit v⟩)

variable (propose : Log ops → List I)

def conform : Prop := ∀ h, ∀ i ∈ propose h, matchesAt ops fit menu h i

def check (h : Log ops) := (propose h).filter (fun i => decide (matchesAt ops fit menu h i))

theorem check_iff (h : Log ops) (i : I) :
    i ∈ check ops fit menu propose h ↔ i ∈ propose h ∧ matchesAt ops fit menu h i := by
  simp only [check,List.mem_filter,decide_eq_true_eq]

theorem checked : conform ops fit menu (check ops fit menu propose) :=
  fun h i hi => ((check_iff ops fit menu propose h i).mp hi).2

theorem unchanged (law : conform ops fit menu propose) :
    check ops fit menu propose = propose := by
  funext h
  exact List.filter_eq_self.mpr fun i hi => decide_eq_true (law h i hi)

def file : Log ops → List I
  | [] => propose []
  | e :: h => file h ++ propose (e :: h)

theorem append (e : Event ops) (h : Log ops) :
    file ops propose (e::h) = file ops propose h ++ propose (e::h) := rfl

theorem listed (h : Log ops) (i : I) :
    i ∈ file ops propose h ↔ ∃ past : Log ops, past <:+ h ∧ i ∈ propose past := by
  induction h with
  | nil =>
    constructor
    · exact fun hi => ⟨[],List.suffix_refl _,hi⟩
    · rintro ⟨past,hp,hi⟩
      obtain rfl := List.suffix_nil.mp hp
      exact hi
  | cons e h ih =>
    rw [append,List.mem_append,ih]
    constructor
    · rintro (⟨past,hp,hi⟩ | hi)
      · exact ⟨past,hp.trans (List.suffix_cons _ _),hi⟩
      · exact ⟨_,List.suffix_refl _,hi⟩
    · rintro ⟨past,⟨a,eq⟩,hi⟩
      cases a with
      | nil =>
        rw [List.nil_append] at eq
        exact .inr (eq ▸ hi)
      | cons x a =>
        exact .inl ⟨past,⟨a,(List.cons.inj eq).2⟩,hi⟩

theorem present (law : conform ops fit menu propose) (h : Log ops) :
    ∀ i ∈ file ops propose h, matchesAt ops fit menu h i := by
  induction h with
  | nil => exact law []
  | cons e h ih =>
    intro i hi
    rcases List.mem_append.mp hi with old | add
    · exact extend ops fit menu (ih i old) e
    · exact law _ i add

theorem exact_file (h : Log ops) (i : I) :
    i ∈ file ops (check ops fit menu propose) h ↔
      ∃ past : Log ops, past <:+ h ∧ i ∈ propose past ∧ matchesAt ops fit menu past i := by
  simp only [listed,check_iff]

theorem transparent (law : conform ops fit menu propose) (choose : Choose ops) :
    OnlineAsk.source ops choose (file ops (check ops fit menu propose)) =
    OnlineAsk.source ops choose (file ops propose) := by rw [unchanged ops fit menu propose law]

end CST2.OnlineFile
#print axioms CST2.OnlineFile.extend
#print axioms CST2.OnlineFile.empty
#print axioms CST2.OnlineFile.check_iff
#print axioms CST2.OnlineFile.checked
#print axioms CST2.OnlineFile.unchanged
#print axioms CST2.OnlineFile.append
#print axioms CST2.OnlineFile.listed
#print axioms CST2.OnlineFile.present
#print axioms CST2.OnlineFile.exact_file
#print axioms CST2.OnlineFile.transparent
