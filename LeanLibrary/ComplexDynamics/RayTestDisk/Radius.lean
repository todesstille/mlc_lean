module

public import LeanLibrary.ComplexDynamics.RayTestDisk.Defs

public section

namespace LeanLibrary.RayTestDisk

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
open LeanLibrary.ExteriorCollar
open LeanLibrary.DoublingLog
open LeanLibrary.InvariantScale
open LeanLibrary.ExteriorRescaling
open LeanLibrary.ExteriorCluster
open LeanLibrary.FiniteClusterLimit
open LeanLibrary.DynamicalRays
open LeanLibrary.RayAccumulation
open LeanLibrary.RationalLanding
open LeanLibrary.DiskOmission

theorem ratio_bounds {D : ℝ} (hd : 2 ≤ D) :
    0 < 1-1/D ∧ 1-1/D < radiusRatio D ∧ radiusRatio D < 1 := by
  -- BEGIN PROOF
  have hp : 0 < D := by linarith
  have hD : 1 / D < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hsmall : 1 / (2 * D) < 1 / D := one_div_lt_one_div_of_lt hp (by linarith)
  have hpos : 0 < 1 / (2 * D) := by positivity
  unfold radiusRatio
  exact ⟨by linarith, by linarith, by linarith⟩
  -- END PROOF

end LeanLibrary.RayTestDisk
