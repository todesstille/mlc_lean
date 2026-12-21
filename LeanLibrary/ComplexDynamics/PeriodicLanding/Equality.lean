module

public import LeanLibrary.ComplexDynamics.PeriodicLanding.Defs

public section

namespace LeanLibrary.PeriodicLanding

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
open LeanLibrary.MultiplierComparison

theorem zero_gap_force {b : ℂ} {C : ℝ} {a : ℕ → ℝ} (hl : Tendsto a atTop (𝓝 0))
    (he : ∀ n : ℕ, ‖b - 1‖ ≤ C * a n) : b = 1 := by
  -- BEGIN PROOF
  have hl' : Tendsto (fun n => C * a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hl.const_mul C
  have hn := ge_of_tendsto hl' (Eventually.of_forall he)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
  -- END PROOF

end LeanLibrary.PeriodicLanding
