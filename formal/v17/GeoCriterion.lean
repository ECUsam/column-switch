import GeoChoose
import GeoStep

/-! Geometric majorant for a full interval of support sizes. Both sides
are squared so half-integral slopes require no real powers. -/
namespace CST2.GeoCriterion
open TensorCover

def numbers (p : Table) (x y r h e k : ℕ) : Prop :=
  let A := 2^165*p.N*p.ρ*r
  let B := p.N*p.a*(x+y)^p.m*p.q^p.b
  let C := y*p.γ
  let D := p.q-1
  let E := y^p.m
  let H := x*p.q
  0<x ∧ 0<y ∧ 1<p.q ∧ 0<C ∧ C≤H ∧ 0<E ∧
    A^2 * B^(2*k) * C^(h*k+e) < D^2 * E^(2*k) * H^(h*k+e) ∧ B^2 * C^h ≤ E^2 * H^h

theorem check (p : Table) (x y r h e k : ℕ)
    (nums : numbers p x y r h e k)
    (start : 1≤p.lo) (stop : p.lo≤p.N)
    (bounds : ∀ M∈slots p, p.b*M≤p.u M ∧ p.u M≤p.m*M ∧ h*M+e ≤ 2*p.u M ∧ p.ω M≤r)
    (small : ∀ M∈slots p, M<k → 2^165*p.N*numerator p M<denom p M) : Checked p := by
  obtain ⟨hx,hy,hq,hc,ch,he,base,step⟩ := nums
  refine ⟨start,stop,fun M hm => (bounds M hm).1,?_⟩
  intro M hm
  by_cases u : M < k
  · exact small M hm u
  obtain ⟨lo,hi,low,hw⟩ := bounds M hm
  exact GeoChoose.price p x y r M hx hy hq hw lo hi
    (GeoStep.propagate hc ch he base step (not_lt.mp u) low)

end CST2.GeoCriterion
#print axioms CST2.GeoCriterion.check
