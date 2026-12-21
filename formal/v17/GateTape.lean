import GateCodec
import KeySchedule

/-! Concrete finite tape coordinates and their serialized labels.
The gate and ordinary indices enumerate distinct prefixes of their
respective classes. The disjointness tests are on the last frame tag
in the opening domain. Setup and anchor inputs have no tag restriction.
Work requests are exactly 64 bytes and lie outside all domain headers. -/
namespace CST2.GateTape
open FramedKey GateReceipt GateCodec KeySchedule
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {P R : Type} (rest : P → ℕ) (after : P → Type) (other : R → Type)

instance [∀ p, Fintype (after p)] [∀ r, Fintype (other r)] (k : Input P R) :
    Fintype (outputs rest after other k) := by
  rcases k with p|x|u|a <;> simp only [outputs] <;> infer_instance

instance [∀ p, NeZero (rest p)] [∀ p, Nonempty (after p)] [∀ r, Nonempty (other r)]
    (k : Input P R) : Nonempty (outputs rest after other k) := by
  rcases k with p|x|u|a <;> simp only [outputs] <;> infer_instance

structure Labels (P R : Type) where
  gate : P → Key
  ordinary : R → Key
  gi : Function.Injective gate
  oi : Function.Injective ordinary
  opening : ∀ p, (gate p).1 = .opening
  tag : ∀ p, finalTag (gate p) = 24 ∨ finalTag (gate p) = 8
  avoid : ∀ r, (ordinary r).1 = .opening →
    finalTag (ordinary r) ≠ 24 ∧ finalTag (ordinary r) ≠ 8 ∧ finalTag (ordinary r) ≠ 9

variable (l : Label) (f : Labels P R)

def message : Input P R → List FramedKey.Byte
  | .inl p => encode l (f.gate p)
  | .inr (.inl x) => ReceiptBytes.request x
  | .inr (.inr (.inl (p,c,u,d))) => ReceiptBytes.post l (f.gate p,⟨c,u,d⟩)
  | .inr (.inr (.inr k)) => encode l (f.ordinary k)

theorem outside (k : Key) (x : Digest × Nonce) : encode l k ≠ ReceiptBytes.request x := by
  intro h
  have e := congrArg List.length h
  rw [encode,List.length_append,header_length,ReceiptBytes.request_length] at e
  omega

theorem before_post (p q : P) (e : Receipt) :
    encode l (f.gate p) ≠ ReceiptBytes.post l (f.gate q,e) := by
  intro he
  have h := congrArg finalTag (encode_inj l he)
  have hz : finalTag (f.gate p) = 9 := by simpa [finalTag,ReceiptBytes.receipt] using h
  rcases f.tag p with a|a <;> rw [hz] at a <;> contradiction

theorem ordinary_gate (r : R) (p : P) :
    encode l (f.ordinary r) ≠ encode l (f.gate p) := by
  intro h
  have e := encode_inj l h
  obtain ⟨h₁,h₂,_⟩ := f.avoid r ((congrArg Prod.fst e).trans (f.opening p))
  rw [e] at h₁ h₂
  exact (f.tag p).elim h₁ h₂

theorem ordinary_post (r : R) (p : P) (e : Receipt) :
    encode l (f.ordinary r) ≠ ReceiptBytes.post l (f.gate p,e) := by
  intro h
  have eq := encode_inj l h
  have hz := (f.avoid r ((congrArg Prod.fst eq).trans (f.opening p))).2.2
  exact hz (by rw [eq]; simp [finalTag, ReceiptBytes.receipt])

theorem message_inj : Function.Injective (message l f) := by
  intro x y h
  rcases x with p|cu|⟨p,c,u,d⟩|r <;> rcases y with q|cv|⟨q,a,v,b⟩|s <;>
    simp only [message] at h
  · rw [f.gi (encode_inj l h)]
  · exact (outside l _ _ h).elim
  · exact (before_post l f _ _ _ h).elim
  · exact (ordinary_gate l f _ _ h.symm).elim
  · exact (outside l _ _ h.symm).elim
  · rw [ReceiptBytes.request_inj h]
  · exact (outside l _ _ h.symm).elim
  · exact (outside l _ _ h.symm).elim
  · exact (before_post l f _ _ _ h.symm).elim
  · exact (outside l _ _ h).elim
  · obtain ⟨hg,hr⟩ := Prod.mk.inj (ReceiptBytes.post_inj l h)
    obtain ⟨hc,hu,hd⟩ := Receipt.mk.inj hr
    rw [f.gi hg,hc,hu,hd]
  · exact (ordinary_post l f _ _ _ h.symm).elim
  · exact (ordinary_gate l f _ _ h).elim
  · exact (outside l _ _ h).elim
  · exact (ordinary_post l f _ _ _ h).elim
  · rw [f.oi (encode_inj l h)]

end CST2.GateTape
#print axioms CST2.GateTape.outside
#print axioms CST2.GateTape.before_post
#print axioms CST2.GateTape.ordinary_gate
#print axioms CST2.GateTape.ordinary_post
#print axioms CST2.GateTape.message_inj
