import FlowSupplyReplay

/-! Conversely, every locally reachable history is realized by any
tape matching its final book. No information about unvisited keys is
needed. Thus local induction does not quantify over spurious cache hits. -/
open scoped Classical
noncomputable section
namespace CST2.FlowSupplyExact
open FlowSupplyLog FlowSupplyReplay
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

variable {J H : Type} {Y : J → Type}

def Matches (L : Book Y H) (w : ∀ k, Y k) : Prop :=
  ∀ k h y, L k = some (h,y) → w k = y

theorem fill [∀ k, Nonempty (Y k)] (L : Book Y H) :
    ∃ w : ∀ k, Y k, Matches L w := by
  refine ⟨fun k => ((L k).map Prod.snd).getD (Classical.arbitrary (Y k)),?_⟩
  intro k h y e
  simp only [e,Option.map_some,Option.getD_some]

variable [DecidableEq J] (M : FreshOrder.Machine Y H) (s : H)
    {n : ℕ} {h : H} {L : Book Y H}

theorem realizes (path : Reach M s n h L) (w : ∀ k, Y k) (matchLog : Matches L w) :
    GateOrder.state M w n s = h ∧ book M s w n = L := by
  induction path with
  | start => exact ⟨rfl,rfl⟩
  | stop _ halt ih =>
    obtain ⟨hs,hb⟩ := ih matchLog
    rw [advance]
    simp only [book,hs,hb,halt,and_self]
  | @miss n h L k _ pick new y ih =>
    have prior : Matches L w := fun j u v e => matchLog j u v (keeps L k h y _ _ _ e)
    obtain ⟨hs,hb⟩ := ih prior
    have val := matchLog k h y (written L k h y new)
    rw [advance]
    simp only [book,hs,hb,pick,val,and_self]
  | @hit n h L k h₀ y _ pick entry ih =>
    obtain ⟨hs,hb⟩ := ih matchLog
    have val := matchLog _ _ _ entry
    have old : L k ≠ none := by rw [entry]; exact Option.some_ne_none _
    rw [advance]
    simp only [book,hs,hb,pick,val,revisit L k h y old,and_self]

theorem exact_reach [∀ k, Nonempty (Y k)] :
    Reach M s n h L ↔ ∃ w, GateOrder.state M w n s = h ∧ book M s w n = L := by
  constructor
  · intro path
    obtain ⟨w,ok⟩ := fill L
    exact ⟨w,realizes M s path w ok⟩
  · rintro ⟨w,rfl,rfl⟩
    exact reachable M s w n

end CST2.FlowSupplyExact
#print axioms CST2.FlowSupplyExact.fill
#print axioms CST2.FlowSupplyExact.realizes
#print axioms CST2.FlowSupplyExact.exact_reach
