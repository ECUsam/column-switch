import V17InstancesDef
import V17LineBase
import V17RowDefs

/-! Convert the uniform certificates to exactly the line and remainder
predicates. The line score counts touching groups, not individual hits. -/
open Finset
open scoped Classical
noncomputable section
namespace CST2.V17Instances
open V17Core V16Lists ProductAverage V16Tail V17Groups
set_option maxHeartbeats 300000
set_option maxRecDepth 11000

theorem filtered {A : Type} {R : Finset A} {p q : A → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} (h : ∀ u, p u ↔ q u) :
    (@Finset.filter A p dp R).card = (@Finset.filter A q dq R).card := by
  apply congrArg Finset.card
  ext u
  rw [@Finset.mem_filter A p dp,@Finset.mem_filter A q dq,h]

theorem touched {A I : Type} (H : A → Finset I) (g : Finset A) (i : I) :
    i ∈ TailScore.touch H g ↔ ∃ z ∈ g, i ∈ H z :=
  Finset.mem_biUnion

theorem mass_eq {X B Y : Type} [Fintype X] [Fintype B] [Fintype Y]
    {e : Cost} {q : ℕ} (M : Model X B Y e q) (R : Finset X) (r : M.ok R)
    (w : Fin e.n → B) (y : Fin e.n → Y) (hit : X → Finset (Fin e.n))
    (ident : ∀ x i, i ∈ hit x ↔ M.hit (w i) (y i) x) :
    mass M R w y = TailScore.mean R (fun x => (hit x).card) := by
  unfold mass TailScore.mean
  rw [← sum_div,← Nat.cast_sum,← Nat.cast_sum,← TailScore.count hit R,M.card R r]
  congr 2
  apply sum_congr rfl
  intro i _
  unfold TailScore.load
  apply filtered
  intro x
  exact (ident x i).symm

variable {F : Type} [Field F] [Fintype F] (a : Sheet) (x : Fin a.n → F)

theorem lines (six : a.p.b = 6)
    (M : Model (Groups F a.k) (Row F a.n a.d) F (lineCost a) (Fintype.card F))
    (ho : M.ok = V17Line.packed a.p.u)
    (hh : M.hit = V17Line.hit x) (hf : M.fee = fun _ _ => 0)
    (cert : Cert M) :
    prob (fun w : Tape F a.n a.d => ¬ V16Lists.lines a (matrix a.k x w)) ≤ 1/2^160 := by
  apply apply_cert M cert (fun w => V16Lists.lines a (matrix a.k x w))
  intro w hw y G pack card
  rw [six] at pack
  obtain ⟨U,hu,hval,hd⟩ := V17Groups.collect (F:=F) (k:=a.k) (G:=G)
    ⟨fun g hg => ⟨subset_univ _,(pack.1 g hg).2⟩,pack.2⟩
  have ok : M.ok U := by rw [ho]; exact ⟨hu.trans card,hd⟩
  have ent := hw U ok y 0 (by simp only [hf,Rat.cast_zero,sum_const_zero])
  let h := CodeProject.hits (matrix a.k x w) (fun _ => True) y
  have he : ∀ g : Groups F a.k, ∀ i : Fin a.n,
      i ∈ TailScore.touch h g.val ↔ M.hit (w i) (y i) g := by
    intro g i
    rw [hh,V17Line.hit,touched]
    apply exists_congr
    intro z
    rw [CodeProject.mem_hits,true_and]
    exact and_congr_right fun _ =>
      iff_of_eq (congrArg (fun u => u = y i) (V16Tail.encode x z w i))
  rw [mass_eq M U ok w y (fun g => TailScore.touch h g.val) he] at ent
  rw [← hval, TailScore.mean, sum_image Subtype.val_injective.injOn,
    card_image_of_injective _ Subtype.val_injective]
  exact ent

theorem remainder
    (M : Model (Fin a.k → F) (Row F a.n a.d) F (remCost a) (Fintype.card F))
    (ho : M.ok = V17Row.admissible a)
    (hh : M.hit = V17Row.response a x) (hf : M.fee = V17Row.fee a x)
    (cert : Cert M) :
    prob (fun w : Tape F a.n a.d =>
      ¬ V16Lists.remainder a (matrix a.k x w) (V16Lists.project x w)) ≤ 1/2^160 := by
  apply apply_cert M cert (fun w =>
    V16Lists.remainder a (matrix a.k x w) (V16Lists.project x w))
  intro w hw y R card sparse
  have ok : M.ok R := by rw [ho]; exact ⟨card,sparse⟩
  have hfee : ((beta a * load (V16Lists.project (k:=a.k) x w) R : ℚ):ℝ) =
      ∑ i, M.fee (w i) R := by
    rw [hf,load,mul_sum]
    push_cast
    apply sum_congr rfl
    intro i _
    rw [← mul_div_assoc,V17Row.fee]
    apply congrArg (fun t : ℕ => (beta a:ℝ) * t / R.card)
    apply Finset.sup_congr rfl
    intro z _
    apply filtered
    intro u
    rfl
  have ent := hw R ok y _ hfee
  let h := CodeProject.hits (matrix a.k x w) (fun _ => True) y
  have he : ∀ z i, i ∈ h z ↔ M.hit (w i) (y i) z := by
    intro z i
    rw [hh,V17Row.response,CodeProject.mem_hits,true_and]
    exact iff_of_eq (congrArg (fun u => u = y i) (V16Tail.encode x z w i))
  rw [mass_eq M R ok w y h he] at ent
  exact ent

end CST2.V17Instances
