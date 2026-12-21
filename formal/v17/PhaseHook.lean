import PhaseKeys
import OnlineExtraction

/-! Compile a protocol-order sequence of scalar and switch reads.
No failure predicate is supplied. In particular the same frozen test
pays for the union over all openings sharing a stream key. -/
open scoped Classical
noncomputable section
namespace CST2.PhaseHook
open GatePath GateReceipt FreshOrder WorkNumbers PhaseRule PhaseKeys ProfileLedger
open ProtocolCharge OnlineExtraction DrawLaw
set_option maxHeartbeats 3300000
set_option maxRecDepth 7600

variable {J P H : Type} [DecidableEq J] {Y : J → Type} {t : ℕ} {r : Profile}
    (M : Machine Y H) (s : H) (D : Codec P Y) (A : Desk D r) (w : ∀ j, Y j)

/-- The interpreter agrees on the entire test function, including
answers not seen on the run. A variable number of rejection draws
is allowed if the program has completed. -/
inductive Aligned (k : J) {U : Type} [Fintype U] (f : U → Prop) (x : U) : Prop
  | raw (e : Y k ≃ U) (read : e (w k) = x)
      (ctx : A.test k (erase k w) = f ∘ e)
  | words {W : Type} [Fintype W] {n : ℕ}
      (e : Y k ≃ (Fin n → W)) (p : LimbProduct.Schedule W U)
      (j : ℕ) (hj : j ≤ n)
      (read : LimbSampling.run j (LimbProduct.program p) (LimbCutoff.take hj (e (w k))) = some x)
      (ctx : A.test k (erase k w) = prefixTest p f ∘ e)

omit [DecidableEq J] in
theorem reflects {k : J} {U : Type} [Fintype U] {f : U → Prop} {x : U}
    (h : Aligned D A w k f x) (hx : f x) : challenge D w A k := by
  unfold challenge
  cases h with
  | raw e read ctx =>
    rw [ctx,Function.comp_apply,read]
    exact hx
  | words e p j hj read ctx =>
    rw [ctx,Function.comp_apply]
    exact ⟨j,hj,x,read,hx⟩

/-- The scalar continuation is needed only if the previous test did
not fire. This allows the projection interpreter to depend on a good
anchor. Each switch produces six raw tests at five distinct stream keys. -/
inductive Script (t : ℕ) : List Prop → Type 1 where
  | done : Script t []
  | scalar {xs : List Prop} {U : Type} [Fintype U] (f : U → Prop) (x : U)
      (a : Use M s D w t) (ctx : Aligned D A w a.key f x)
      (rest : ¬f x → Script t xs) : Script t (f x :: xs)
  | turn {xs : List Prop} {Z B E : Type} [Fintype Z] [Fintype B] [Fintype E]
      (p : ℕ → Tape Z B E → Prop) (l b c : Tape Z B E → Prop)
      (f : ℕ → Tape Z B E → Prop) (bounds : ℕ → ℚ)
      (hp : Adaptive.PrefixBounds (hist Z B E) p bounds) (v : Tape Z B E)
      (a : Fin 5 → Use M s D w t) (unique : Function.Injective (fun u => (a u).key))
      (U : Fin 5 → Type) [∀ u, Fintype (U u)] (read : ∀ u, Tape Z B E → U u)
      (ctx : ∀ u, Aligned D A w (a u).key (cylinder p l b c f u (read u) v) (read u v))
      (rest : Script t xs) :
      Script t (l v :: b v :: c v :: f 1 v :: f 2 v :: f 3 v :: xs)

/-- This branch is syntactic padding. The short-circuit rule never
reaches a continuation following a scalar hit. -/
def unused (i : Fin t) : (xs : List Prop) → Route t xs
  | [] => .done
  | p :: ps => .push (.one p i) (unused i ps)

def route : {xs : List Prop} → Script M s D A w t xs → Route t xs
  | _, .done => .done
  | _, @Script.scalar _ _ _ _ _ _ _ _ _ _ _ _ xs _ _ f x a _ rest =>
    .push (.one (f x) (index M s D w a))
      (if h : ¬f x then route (rest h) else unused (index M s D w a) xs)
  | _, @Script.turn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p l b c f bounds hp v a uniq _ _ _ _ rest =>
    .push (.switch p l b c f bounds hp v
      ⟨fun u => index M s D w (a u),index_inj M s D w a uniq⟩)
      (route rest)

theorem paid_slot {xs : List Prop} (sc : Script M s D A w t xs) (i : Fin t)
    (h : ProtocolCharge.first (route M s D A w sc) i) : marked M s D w A i := by
  induction sc with
  | done => exact False.elim h
  | scalar f x a ctx rest ih =>
    rw [route,ProtocolCharge.first] at h
    rcases h with h | ⟨hn,hm⟩
    · exact ⟨a,h.1,reflects D A w ctx h.2⟩
    · have no : ¬f x := fun hx => hn _ ⟨rfl,hx⟩
      rw [dite_eq_left no] at hm
      exact ih no hm
  | turn p l b c f bounds hp v a uniq U read ctx rest ih =>
    rw [route,ProtocolCharge.first] at h
    rcases h with h | ⟨_,hm⟩
    · obtain ⟨u,he,hu⟩ := h
      exact ⟨a u,he,reflects D A w (ctx u) ⟨v,(hist _ _ _ u).refl _,rfl,hu⟩⟩
    · exact ih hm

variable {I F K C : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
    [Fintype C] {a b : ℕ}
    (tr : (∀ j, Y j) → I → PathOpening.Transcript F K C a b)
    (exec : (∀ j, Y j) → I → Prop)

abbrev Schedule (t : ℕ) :=
  ∀ x i, ready tr exec x i → Script M s D A x t (PathOpening.entries (tr x i))

variable (S : Schedule M s D A tr exec t)

def routing : Routing tr exec t :=
  fun x i h => route M s D A x (S x i h)

def bill := invoice tr exec (routing M s D A tr exec S)

theorem marked_bill (i : Fin t) (x : ∀ j, Y j)
    (h : bill M s D A tr exec S i x) : marked M s D x A i := by
  obtain ⟨k,hk,he⟩ := h
  exact paid_slot M s D A x (S x k hk) i he

theorem read (i : Fin t) (x : ∀ j, Y j) (k : J)
    (h : fresh M s x i.val k) :
    ReadAt k x (bill M s D A tr exec S i) r (PhaseKeys.charge D r k) := by
  refine PhaseRule.readAt (A.law k (erase k x)) ?_
  exact fun y hy => replay M s D x A h y (marked_bill M s D A tr exec S i _ hy)

theorem parsed : Parsed M s D (invoice tr exec (routing M s D A tr exec S)) r where
  rates p := by
    rw [A.price]
    cases A.stage p with
    | terminal => exact .inl rfl
    | adjacent o a h => exact .inr ⟨o,a,h,rfl⟩
  tag i x he := by
    obtain ⟨a,hi,_⟩ := marked_bill M s D A tr exec S i x he
    rw [← hi]
    exact PhaseKeys.tag M s D x a
  ordinary i x k hf hk := by
    have h := read M s D A tr exec S i x k hf
    rw [PhaseKeys.charge,hk] at h
    exact h
  gated i x p e he := by
    have h := read M s D A tr exec S i x _ ((at_post M s x D _ p e).mp he)
    rw [PhaseKeys.charge,(D.post_iff _ p e).mpr rfl] at h
    exact h

theorem cover [∀ j, Fintype (Y j)] (hr : r ∈ profiles) :
    GateLocal.Cover M s D (invoice tr exec (routing M s D A tr exec S)) r :=
  ProfileLedger.cover M s D _ hr (parsed M s D A tr exec S)

end CST2.PhaseHook
#print axioms CST2.PhaseHook.reflects
#print axioms CST2.PhaseHook.paid_slot
#print axioms CST2.PhaseHook.marked_bill
#print axioms CST2.PhaseHook.read
#print axioms CST2.PhaseHook.parsed
#print axioms CST2.PhaseHook.cover
