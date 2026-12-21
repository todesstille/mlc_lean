module

public import LeanLibrary.ComplexDynamics.ExternalApproximants.Defs

public section

namespace LeanLibrary.ExternalApproximants

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical

theorem radicand_ne {c : ℂ} {F : ℂ → ℂ} (ha : Approx c F) (hc : c ∉ outside c) {z : ℂ} (hz : z ∈ unitBall) :
    radicand c F z ≠ 0 := by
  -- BEGIN PROOF
  by_cases hn : z = 0
  · simpa [hn, radicand] using (real_start_ne ha.start).1
  · intro he
    have hz' : z ∈ puncturedBall := ⟨hz, fun h ↦ hn (mem_singleton_iff.mp h)⟩
    have hout := ha.escapes (punctured_square hz')
    have hF : F (z ^ 2) = c * z ^ 2 := sub_eq_zero.mp he
    change F (z ^ 2) / z ^ 2 ∈ outside c at hout
    rw [hF, mul_div_cancel_right₀ _ (pow_ne_zero 2 hn)] at hout
    exact hc hout
  -- END PROOF

end LeanLibrary.ExternalApproximants
