module

public import LeanLibrary.ComplexDynamics.MultiplierComparison.Defs

public section

namespace LeanLibrary.MultiplierComparison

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
open LeanLibrary.RayTestDisk
open LeanLibrary.RayOmission
open LeanLibrary.RayReturn

theorem ratio_inequality {f g : ℂ → ℂ} {C : ℝ} {z : ℂ} (x : ℂ)
    (h : ‖f z - z‖ ≤ C * ‖g z - z‖) : jumpRatio f x z ≤ C * jumpRatio g x z := by
  -- BEGIN PROOF
  rw [jumpRatio, jumpRatio, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (norm_nonneg _)
  -- END PROOF

end LeanLibrary.MultiplierComparison
