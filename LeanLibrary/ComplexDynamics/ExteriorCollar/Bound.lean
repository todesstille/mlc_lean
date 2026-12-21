module

public import LeanLibrary.ComplexDynamics.ExteriorCollar.Defs

public section

namespace LeanLibrary.ExteriorCollar

open Complex Function Filter Metric Set Topology
open scoped Topology
open LeanLibrary.DiskRadical
open LeanLibrary.ExternalApproximants
open LeanLibrary.ExternalContraction
open LeanLibrary.ExternalSeries
open LeanLibrary.ExternalInfinity
open LeanLibrary.ExternalEscape
open LeanLibrary.ExternalUniformization
open LeanLibrary.ExternalCoordinate
open LeanLibrary.ExternalPotential
open LeanLibrary.DirectMotion
open LeanLibrary.ExteriorLogarithm
open LeanLibrary.GermTransfer

theorem collar_bound {c z : ℂ} {g : ℂ → ℂ} (h : ExternalSeries c g) (hz : z ∈ puncturedBall)
    (he : ‖z‖ = Real.exp (-(depth z))) :
    ‖externalPoint g z‖ ≤ 4 * Real.exp (depth z) := by
  -- BEGIN PROOF
  rw [externalPoint, norm_div, he, Real.exp_neg, div_inv_eq_mul]
  exact mul_le_mul_of_nonneg_right (h.bound z hz.1) (Real.exp_pos _).le
  -- END PROOF

end LeanLibrary.ExteriorCollar
