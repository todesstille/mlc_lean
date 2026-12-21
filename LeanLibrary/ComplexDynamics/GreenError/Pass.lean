module

public import LeanLibrary.ComplexDynamics.GreenError.Defs

public section

namespace LeanLibrary.GreenError

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical LeanLibrary.ExternalApproximants LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries LeanLibrary.ExternalInfinity LeanLibrary.ExternalEscape LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalPotential LeanLibrary.ExteriorLogarithm LeanLibrary.ReturnHeights
open LeanLibrary.ParameterHeight

theorem upper_to_limit {c z : ℂ}
    (hi : ∀ n : ℕ, logSize ((quadraticMap c)^[n] z) + logCost c ≤
      (2:ℝ)^n * (logSize z + logCost c))
    (hl : Tendsto (fun n => heightApprox n c z) atTop (𝓝 (potential c z))) :
    potential c z ≤ logSize z + logCost c := by
  -- BEGIN PROOF
  have hc : 0 ≤ logCost c := Real.log_nonneg (by linarith [norm_nonneg c])
  apply le_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  rw [heightApprox, inv_pow]
  exact (inv_mul_le_iff₀ (by positivity)).mpr
    ((le_add_of_nonneg_right hc).trans (hi n))
  -- END PROOF

end LeanLibrary.GreenError
