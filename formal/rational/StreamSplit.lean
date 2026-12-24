import StreamParser

/-! A reversible swap realizes the finite-alphabet split used by a request.
The swap does not condition on the read finishing. On exhaustion the
entire target label comes from the extra coordinate. -/
noncomputable section
open scoped Classical
namespace RationalSwitch.Stream
namespace Parser
variable {X A : Type}

def exchange (p : Parser X A) (w : List X × A) : List X × A :=
  match p.read w.1 with
  | none => w
  | some (a,ys) => (p.put w.1 w.2 ys,a)

theorem exchange_length (p : Parser X A) (w : List X × A) :
    (p.exchange w).1.length = w.1.length := by
  cases h : p.read w.1 with
  | none => simp [exchange,h]
  | some t =>
    obtain ⟨a,ys⟩ := t
    simpa only [exchange,h] using (p.edit h w.2 ys rfl).2.1

theorem exchange_twice (p : Parser X A) (w : List X × A) :
    p.exchange (p.exchange w) = w := by
  cases h : p.read w.1 with
  | none => simp [exchange,h]
  | some t =>
    obtain ⟨a,ys⟩ := t
    obtain ⟨r,_,b⟩ := p.edit h w.2 ys rfl
    simp [exchange,h,r,b]

abbrev Slice (X A : Type) (n : ℕ) := {w : List X × A // w.1.length = n}

def slice (X A : Type) (n : ℕ) : ((Fin n → X) × A) ≃ Slice X A n :=
  Equiv.ofBijective (fun w => ⟨(List.ofFn w.1,w.2), List.length_ofFn⟩)
    (by
      constructor
      · intro a b h
        obtain ⟨hv,ha⟩ := Prod.mk.inj (congrArg Subtype.val h)
        exact Prod.ext (List.ofFn_injective hv) ha
      · rintro ⟨⟨xs,a⟩,h⟩
        change xs.length = n at h
        subst n
        exact ⟨(xs.get,a),Subtype.ext (Prod.ext (List.ofFn_get _) rfl)⟩)

def flip (p : Parser X A) (n : ℕ) : Equiv.Perm (Slice X A n) :=
  Function.Involutive.toPerm (fun w =>
    ⟨p.exchange w.val, (p.exchange_length w.val).trans w.property⟩)
    (fun w => Subtype.ext (p.exchange_twice w.val))

def split (p : Parser X A) (n : ℕ) : ((Fin n → X) × A) ≃ (A × (Fin n → X)) :=
  (((slice X A n).trans (p.flip n)).trans (slice X A n).symm).trans (Equiv.prodComm _ _)

theorem split_first (p : Parser X A) {n : ℕ} (w : (Fin n → X) × A) :
    (p.split n w).1 = (p.exchange (List.ofFn w.1,w.2)).2 := by
  exact congrArg (fun s : Slice X A n => s.val.2)
    ((slice X A n).apply_symm_apply (p.flip n (slice X A n w)))

/-- Only successful reads count as completed verifications. The fallback
coordinate cannot influence their value, even for an extended stream. -/
theorem split_prefix (p : Parser X A) {n : ℕ} {w : Fin n → X}
    {a : A} {xs ys zs : List X} (h : p.read xs = some (a,ys))
    (pre : List.ofFn w = xs ++ zs) (padding : A) :
    (p.split n (w,padding)).1 = a := by
  rw [split_first]
  simp [exchange,pre,p.extend h zs]

theorem split_empty (p : Parser X A) {n : ℕ} {w : Fin n → X}
    (h : p.read (List.ofFn w) = none) (padding : A) :
    (p.split n (w,padding)).1 = padding := by
  rw [split_first]
  simp [exchange,h]

end Parser
end RationalSwitch.Stream