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

theorem ratio_limit {f : ℂ → ℂ} {a x : ℂ} (hd : HasDerivAt f a x)
    (he : ∀ z, jumpRatio f x z = ‖slope (fun w => f w - w) x z‖) :
    Tendsto (jumpRatio f x) (𝓝[≠] x) (𝓝 ‖a-1‖) := by
  -- BEGIN PROOF
  have ht := (hd.sub (hasDerivAt_id' x)).tendsto_slope.norm
  exact ht.congr' (Eventually.of_forall fun z => (he z).symm)
  -- END PROOF

end LeanLibrary.MultiplierComparison
