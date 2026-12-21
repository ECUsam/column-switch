import PermBridge

/-! A trace is indexed by the original program. Each constructor checks
one instruction against the same sample and the same graph. Its data
contain neither a compiled strategy nor a claim about terminal laws. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.RawTrace
open OnlineCells OnlineLoss PermLog PermProgram PermCells PermCompile PermCompletion
set_option maxHeartbeats 3300000
set_option maxRecDepth 6800

variable {Ω W R D : Type} [Fintype R] [Fintype D] [Zero R] [Zero D]
  {t p : ℕ} {mix : R → R ≃ R} {G : Log R D} {s : Finset Ω}
  {out : Ω → W} {logs : Ω → Log R D}

inductive Run (mix : R → R ≃ R) (t : ℕ) (out : Ω → W) (logs : Ω → Log R D) :
    Log R D → Program (R × D) W → Finset Ω → Prop
  | done {G : Log R D} {s : Finset Ω} {w : W} (emit : ∀ u ∈ s, out u = w ∧ logs u = G) :
      Run mix t out logs G (.done w) s
  | coin {G : Log R D} {s : Finset Ω} {X : Type} [Fintype X] {k : Law X}
      {next : X → Program (R × D) W} (ans : Ω → X) (law : splitLaw s ans k)
      (branch : ∀ a, (child s ans a).Nonempty →
         Run mix t out logs G (next a) (child s ans a)) :
      Run mix t out logs G (.coin k next) s
  | replay {G : Log R D} {s : Finset Ω} {x y : R × D} {cut : W} {next : R × D → Program (R × D) W} (e : (x,y) ∈ G)
      (more : Run mix t out logs G (next y) s) :
      Run mix t out logs G (.ask x cut next) s
  | reverse {G : Log R D} {s : Finset Ω} {x y : R × D} {cut : W} {next : R × D → Program (R × D) W} (e : (x,y) ∈ G)
      (more : Run mix t out logs G (next x) s) :
      Run mix t out logs G (.invert y cut next) s
  | capped {G : Log R D} {s : Finset Ω} {x : R × D} {cut : W} {next : R × D → Program (R × D) W} (fresh : ¬known G x) (full : t ≤ G.card)
      (emit : ∀ u ∈ s, out u = cut ∧ logs u = G) :
      Run mix t out logs G (.ask x cut next) s
  | limited {G : Log R D} {s : Finset Ω} {y : R × D} {cut : W} {next : R × D → Program (R × D) W} (fresh : ¬seen G y) (full : t ≤ G.card)
      (emit : ∀ u ∈ s, out u = cut ∧ logs u = G) :
      Run mix t out logs G (.invert y cut next) s
  | ask {G : Log R D} {s : Finset Ω} {x : R × D} {cut : W} {next : R × D → Program (R × D) W}
      (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
      (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
      (hx : ¬known G x) (ans : Ω → R × D)
      (law : splitLaw s ans (PermOnline.forward hr hd hp ht hg x).model)
      (branch : ∀ y, (child s ans y).Nonempty →
        Run mix t out logs (insert (x,y) G) (next y) (child s ans y)) :
      Run mix t out logs G (.ask x cut next) s
  | invert {G : Log R D} {s : Finset Ω} {y : R × D} {cut : W} {next : R × D → Program (R × D) W}
      (hr : Fintype.card R = 2^1344) (hd : Fintype.card D = 2^256)
      (hp : G.card < t) (ht : t ≤ 2^128) (hg : Good mix G)
      (hy : ¬seen G y) (ans : Ω → R × D)
      (law : splitLaw s ans (PermOnline.backward hr hd hp ht hg).model)
      (branch : ∀ x, (child s ans x).Nonempty →
        Run mix t out logs (insert (x,y) G) (next x) (child s ans x)) :
      Run mix t out logs G (.invert y cut next) s

def Builds (mix : R → R ≃ R) (t : ℕ) (out : Ω → W) (logs : Ω → Log R D)
    (G : Log R D) (c : Program (R × D) W) (s : Finset Ω) :=
  ∃ d : Exec W t G.card,
    Nodes mix out (fun u => (logs u).card) logs G d s ∧ Exact t G.card G c d

theorem emit {c : Program (R × D) W} {w : W}
    (he : ∀ u ∈ s, out u = w ∧ logs u = G) (e : ∀ π f, pay t c G π f = f w) :
    Builds mix t out logs G c s := by
  refine ⟨.stop w,.stop (fun u hu => ⟨(he u hu).1,congrArg Finset.card (he u hu).2,
    (he u hu).2⟩),?_⟩
  intro f
  simp only [e,expect,sum_const,nsmul_eq_mul]

theorem again {c z : Program (R × D) W}
    (b : Builds mix t out logs G z s)
    (h : ∀ π ∈ pool G, ∀ f, pay t c G π f = pay t z G π f) :
    Builds mix t out logs G c s := by
  obtain ⟨d,l,e⟩ := b
  exact ⟨d,l,fun f => (e f).trans (sum_congr rfl fun π hπ => (h π hπ f).symm)⟩

theorem select {c : Program (R × D) W}
    (h : s.Nonempty → Builds mix t out logs G c s) (eq : s.Nonempty → G.card = p) :
    ∃ d : Exec W t p, (s.Nonempty → Nodes mix out (fun u => (logs u).card) logs G d s) ∧
      Exact t p G c d := by
  by_cases hn : s.Nonempty
  · obtain ⟨d,l,e⟩ := h hn
    have ep := eq hn
    subst p
    exact ⟨d,fun _ => l,e⟩
  · obtain ⟨d,e⟩ := outside (t:=t) (p:=p) (pool G) c G
    exact ⟨d,fun u => (hn u).elim,e⟩

end CST2.RawTrace
#print axioms CST2.RawTrace.emit
#print axioms CST2.RawTrace.again
#print axioms CST2.RawTrace.select
