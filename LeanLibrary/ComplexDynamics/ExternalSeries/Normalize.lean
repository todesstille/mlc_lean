module

public import LeanLibrary.ComplexDynamics.ExternalSeries.Defs

public section

namespace LeanLibrary.ExternalSeries

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction

theorem limit_normalized {g : ℂ → ℂ} {c : ℂ} (he : ∀ z ∈ unitBall, g z ^ 2 = g (z^2) - c*z^2)
    (hr : 1 ≤ (g 0).re) : g 0 = 1 := by
  -- BEGIN PROOF
  have hz : (0 : ℂ) ∈ unitBall := mem_ball_self zero_lt_one
  have hsq : g 0 ^ 2 = g 0 := by simpa using he 0 hz
  have hn : g 0 ≠ 0 := norm_pos_iff.mp
    (zero_lt_one.trans_le (hr.trans (Complex.re_le_norm (g 0))))
  apply mul_left_cancel₀ hn
  simpa only [pow_two, mul_one] using hsq
  -- END PROOF

end LeanLibrary.ExternalSeries
