import WireTrace

/-! The pre-challenge packet depends on completed rounds and the
current pair of coefficients. The current challenge and subsequent
rounds are absent from the premise. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Wire
open Compose
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {K R : Type} [Field K] {n : ℕ}

def Prior (u v : Rounds K n) (j : Fin n) :=
  (∀ a : Fin n, a.val < j.val → u a = v a) ∧
    (u j).a = (v j).a ∧ (u j).b = (v j).b

theorem prior_packet (s : State K R n) (u v : Rounds K n) (j : Fin n) (h : Prior u v j) :
    packet s u j = packet s v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      simp only [packet, data, h.2.1, h.2.2]
      rfl
    | succ i =>
      have head : u 0 = v 0 := h.1 0 (Nat.zero_lt_succ _)
      have tail : Prior (next u) (next v) i :=
        ⟨fun a ha => h.1 a.succ (Nat.succ_lt_succ ha),h.2⟩
      simp only [packet, head]
      exact ih _ (next u) (next v) i tail

variable {B F : Type} [Field B] {k l c : Bool}

def SameStart (s p : Sheet B F K l c) :=
  s.page = p.page ∧ s.form = p.form ∧ s.sample = p.sample ∧
    s.first = p.first ∧ s.draw = p.draw ∧ s.η = p.η

variable [Field F] [Algebra B K] [Algebra F K] [Fintype F] [Fintype K]
  (d : HeadCode F K k l) (e : Layout K)

theorem same_initial (s p : Sheet B F K l c) (h : SameStart s p) :
    initial d e s = initial d e p := by
  obtain ⟨hp,hf,hs,hr,ha,hw⟩ := h
  simp only [initial,hp,hf,hs,hr,ha,hw]

theorem same_final (s p : Sheet B F K l c) (h : SameStart s p)
    (hu : s.early = p.early) (hh : s.h = p.h) :
    finalState d e s = finalState d e p := by
  simp only [finalState, mid, same_initial d e s p h, hu, hh]

end RationalSwitch.Wire

