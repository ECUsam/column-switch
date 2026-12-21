import V16Schedule

/-! Each coordinate owns a test selected from all the other answers.
Its first use and receipt validity are computed from the machine. -/
open Function
open scoped Classical
noncomputable section
namespace CST2.V16Menu
open GateReceipt GatePath FreshOrder TapeFees DualCharges DualRegister DualDocket
set_option maxRecDepth 18000
set_option maxHeartbeats 4400000
set_option genSizeOf false
set_option genInjectivity false

variable {J P S : Type} [DecidableEq J] {Y : J → Type} [∀ j, Fintype (Y j)]
  {p : ℕ} (M : Machine Y S) (s : S) (D : Codec P Y)

def cap (p : ℕ) (k : J) : ℚ :=
  match D.decode k with
  | .post a _ => (D.rate a).1
  | _ => HybridLocal.beta p .hybrid

structure Menu (p : ℕ) where
  rate : ∀ a, D.rate a ∈ HybridLocal.etas p .hybrid ∧ 0 ≤ (D.rate a).1
  select : ∀ k : J, Others Y k → {f : Fee (Y k) // f.amount ≤ cap D p k}

variable {D} (m : Menu D p) (t : ℕ) (w : ∀ j, Y j)

def available (k : J) : Prop :=
  k ∈ keys M w t s ∧ stream (D.decode k) ∧
    ∀ a e, D.decode k = .post a e → valid (book M s w D t) a e

def fired (i : Fin t) : Prop :=
  ∃ k, fresh M s w i.val k ∧ available M s (D:=D) t w k ∧
    (m.select k (others k w)).val.test (w k)

omit [∀ j, Fintype (Y j)] in
theorem unchanged {n : ℕ} {k : J} (h : fresh M s w n k) (b : Y k) :
    fresh M s (update w k b) n k := by
  have a := (FreshOrder.eligible M k w b (n+1) s).mpr
    ((seen M s w n k).mpr (.inr h))
  exact ((seen M s _ n k).mp a).resolve_left
    (fun h' => h.2 ((FreshOrder.eligible M k w b n s).mp h'))

theorem one (i : Fin t) (k : J) (h : fresh M s w i.val k) :
    FreshLedger.paid (fun v => fired M s m t v i) (cap D p k) k w := by
  refine ⟨(m.select k (others k w)).val, (m.select k (others k w)).property, ?_⟩
  rintro b ⟨l,hl,_,hf⟩
  have eq : l = k := Option.some.inj (hl.1.symm.trans (unchanged M s w h b).1)
  subst l
  rw [others_update, update_self] at hf
  exact hf

/-- Match the whole test, including values away from the observed answer. -/
def Reads {A : Type} [Fintype A] (f : Fee A) (x : A) : Prop :=
  ∃ k, available M s (D:=D) t w k ∧ ∃ decode : Y k → A,
    decode (w k) = x ∧ (m.select k (others k w)).val.test = fun b => f.test (decode b)

theorem used {A : Type} [Fintype A] {f : Fee A} {x : A}
    (r : Reads M s m t w f x) (h : f.test x) : ∃ i, fired M s m t w i := by
  obtain ⟨k,a,d,rfl,he⟩ := r
  obtain ⟨i,hi,fr⟩ := (occurs M s w t k).mp a.1
  exact ⟨⟨i,hi⟩,k,fr,a,by rw [he]; exact h⟩

variable {Spec F K : Type} [Field F] [Field K] [Fintype F] [Fintype K]
    [Algebra F K] [CharP F p] {c : Config Spec F K p}
    (z : (∀ j, Y j) → Result c t)

/-- Keep early crossings even on paths without a completed opening. -/
def ledger (v : ∀ j, Y j) : Result c t :=
  ⟨(z v).journal, (z v).batch.draws, [], fun i => [fired M s m t v i]⟩

theorem record (i : Fin t) :
    event (ledger M s m t z) i w ↔ fired M s m t w i := by
  change (PathEvents.hit [fired M s m t w i] ∨ _) ↔ _
  rw [PathEvents.cons]
  constructor
  · rintro ((yes|⟨_,h,_⟩)|⟨_,h,_⟩)
    · exact yes
    · cases h
    · cases h
  · exact fun h => .inl (.inl h)

theorem cover : V16Schedule.Cover M s D (ledger M s m t z) where
  rate := m.rate
  active := by
    intro i v ev
    obtain ⟨_,hf,ha,_⟩ := (record M s m t v z i).mp ev
    rw [current M s v D hf]
    exact ha.2.1
  valid_post := by
    intro i v a e hs ev
    obtain ⟨_,hf,ha,_⟩ := (record M s m t v z i).mp ev
    exact ha.2.2 a e ((current M s v D hf).symm.trans hs)
  ordinary := by
    intro i v k hf _ hn
    have eq : cap D p k = HybridLocal.beta p .hybrid := by
      unfold cap
      split
      · rename_i a e he
        exact (hn a e he).elim
      · rfl
    rw [← eq, show event (ledger M s m t z) i = (fun u => fired M s m t u i)
      from funext fun u => propext (record M s m t u z i)]
    exact one M s m t v i k hf
  post := by
    intro i v a e hs
    have eq : cap D p (D.post a e) = (D.rate a).1 := by
      rw [cap,(D.post_iff _ _ _).mpr rfl]
    rw [← eq, show event (ledger M s m t z) i = (fun u => fired M s m t u i)
      from funext fun u => propext (record M s m t u z i)]
    exact one M s m t v i _ ((at_post M s v D _ a e).mp hs)

variable [Fintype J] [∀ j, Nonempty (Y j)]

def audit : Audit (ledger M s m t z) :=
  V16Schedule.audit M s D _ (cover M s m t z)

end CST2.V16Menu
