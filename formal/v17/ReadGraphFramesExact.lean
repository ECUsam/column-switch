import ReadGraphFramesSetup

/-! Exact schedule count, and the converse at the setup stopping log.
The converse uses the budget-fit condition. After a cutoff there might
instead be a usable shorter prefix, and later calls may append data. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.ReadGraphFramesExact
open PermLog PermPath FramedKey PadKey RawTrace PermProgram ReadGraphFrames
open ReadGraphFramesSetup
set_option maxHeartbeats 2800000
set_option maxRecDepth 9500

/-- Number of forward instructions along each full answer branch,
counting replays. A cutoff may terminate the program earlier. -/
inductive Calls {Y : Type} : ℕ → Query Y → Prop
  | done (y : Y) : Calls 0 (.done y)
  | ask {n : ℕ} {x : Point} {cut : Y} {next : Point → Query Y}
      (more : ∀ z, Calls n (next z)) : Calls (n+1) (.ask x cut next)

variable {Y W X Ω : Type} {t m n h : ℕ} {l : Label} {k : Key}
  {cut : Y} {G : Graph}

theorem absorption (p : List Block) (next : Point → Query Y)
    (a : ∀ z, Calls n (next z)) : Calls (p.length+n) (absorb p cut next) := by
  induction p generalizing next n with
  | nil => rw [absorb,List.length_nil,Nat.zero_add]; exact a _
  | cons b p ih =>
    rw [absorb,List.length_cons,show p.length+1+n = p.length+(n+1) by omega]
    exact ih _ (fun _ => .ask a)

theorem extra (n : ℕ) (z : Point) (f : (Fin (n+1) → Block) → Y) :
    Calls n (squeeze n z cut (fun v => .done (f v))) := by
  induction n generalizing z with
  | zero => rw [squeeze]; exact .done _
  | succ n ih =>
    rw [squeeze]
    exact .ask (fun y => ih y (fun v => f (prepend z.1 v)))

variable (e : Block ≃ (Fin m → W)) [Fintype W] [Fintype X] (P : LimbProduct.Schedule W X)

theorem cost (l : Label) (k : Key) (n : ℕ) :
    Calls ((padded l k).length+n) (setup l k n e P) :=
  absorption _ _ (fun z => extra n z (sample e P))

omit [Fintype W] in
theorem length_bound {v : Fin h → W} {hk : h ≤ KeyWords.size l t k * m}
    (seen : SamplerRead.Seen (JointSelect.addr l t k) e G h hk v)
    (bd : StreamBound.Bounded xorRate G)
    (cap : G.card ≤ (padded l k).length+n) : h ≤ (n+1)*m := by
  by_contra bad
  let a : Fin h := ⟨(n+1)*m,lt_of_not_ge bad⟩
  let j : Fin (KeyWords.size l t k) × Fin m := finProdFinEquiv.symm (Fin.castLE hk a)
  obtain ⟨z,tr,_⟩ := seen a
  have short := (bd _ _ tr).trans cap
  change (reversePath l (k,j.1.val)).length ≤ (padded l k).length+n at short
  rw [reversePath,List.length_append,List.length_replicate] at short
  have hj : j.1.val < n+1 := by dsimp only at short; omega
  have same : finProdFinEquiv j = Fin.castLE hk a := finProdFinEquiv.apply_symm_apply _
  have less : (finProdFinEquiv j).val < (n+1)*m :=
    (finProdFinEquiv ((⟨j.1.val,hj⟩ : Fin (n+1)),j.2)).isLt
  rw [same] at less
  exact (lt_irrefl ((n+1)*m)) less

theorem converse {v : Fin (n+1) → Block} (prod : Produced l k 0 G v)
    (fit : n+1 ≤ KeyWords.size l t k) (hg : Good xorRate G)
    (bd : StreamBound.Bounded xorRate G) (cap : G.card ≤ (padded l k).length+n)
    {x : X} (ok : ReadGraph.parse (JointSelect.addr l t k) e P G = some x) :
    sample e P v = some x := by
  obtain ⟨h,hk,y,seen,res⟩ := ReadGraph.sound _ _ _ _ _ ok
  have len := length_bound e seen bd cap
  have other := visible e prod fit len
  have eq : y = LimbCutoff.take len (LimbRate.flatten (n+1) e v) := by
    funext i
    obtain ⟨z,tr,hz⟩ := seen i
    obtain ⟨a,ta,ha⟩ := other i
    have m := PermSteps.same_end xorRate hg tr ta
    subst a
    exact hz.symm.trans ha
  rw [eq] at res
  exact LimbCutoff.extend len _ _ x res

theorem exact_read {out : Ω → Option X} {logs : Ω → Graph} {s : Finset Ω} {w : Ω}
    (r : Run xorRate t out logs ∅ (setup l k n e P) s) (hw : w ∈ s)
    (fit : n+1 ≤ KeyWords.size l t k) :
    ReadGraph.parse (JointSelect.addr l t k) e P (logs w) = out w := by
  obtain ⟨v,prod,eq,cap⟩ := enough e P r hw fit
  obtain ⟨d,home,_⟩ := RawBuild.compile r
  have bd := (StreamBound.limit home StreamBound.start (by simp) hw).1
  have hg := PermSteps.maintained xorRate (PermCells.final_log home hw).1 (initial xorRate)
  cases h : ReadGraph.parse (JointSelect.addr l t k) e P (logs w) with
  | some x => exact (eq.trans (converse e P prod fit hg bd cap h)).symm
  | none =>
    cases ho : out w with
    | none => rfl
    | some x => exact h.symm.trans (success e P r hw ho)

/-- No supplied execution witness. For any feasible block count,
the program has a joint realization with the independently assigned
rates. At every sample the parser equals the actual capped sampler,
including the unfinished case. -/
theorem realization (l : Label) (k : Key) (n : ℕ)
    (ht : t ≤ 2^128) (fit : n+1 ≤ KeyWords.size l t k) :
    ∃ N : ℕ, 0 < N ∧ ∃ logs : StreamFramed.Sample l t N → Graph,
      let out := fun w : StreamFramed.Sample l t N =>
        sample e P (fun i => (w.1 (JointSelect.first l t k fit i)).1)
      Run xorRate t out logs ∅ (setup l k n e P) univ ∧
      ∀ w, ReadGraph.parse (JointSelect.addr l t k) e P (logs w) = out w := by
  obtain ⟨N,hN,out,logs,run,_,read,_⟩ := StreamFramed.run l ht (setup l k n e P)
  let value := fun w : StreamFramed.Sample l t N =>
    sample e P (fun i => (w.1 (JointSelect.first l t k fit i)).1)
  have same (w : StreamFramed.Sample l t N) : value w = out w := by
    obtain ⟨v,prod,eq,_⟩ := enough e P run (mem_univ w) fit
    rw [eq]
    apply congrArg (sample e P (n:=n))
    funext i
    obtain ⟨z,tr,hz⟩ := prod i
    rw [Nat.zero_add] at tr
    obtain ⟨_,rate⟩ := read w k i.val z tr
    exact rate.symm.trans hz
  refine ⟨N,hN,logs,RawPaste.agree run (fun w _ => ⟨same w,rfl⟩),?_⟩
  exact fun w => (exact_read e P run (mem_univ w) fit).trans (same w).symm

end CST2.ReadGraphFramesExact
#print axioms CST2.ReadGraphFramesExact.absorption
#print axioms CST2.ReadGraphFramesExact.extra
#print axioms CST2.ReadGraphFramesExact.cost
#print axioms CST2.ReadGraphFramesExact.length_bound
#print axioms CST2.ReadGraphFramesExact.converse
#print axioms CST2.ReadGraphFramesExact.exact_read
#print axioms CST2.ReadGraphFramesExact.realization
