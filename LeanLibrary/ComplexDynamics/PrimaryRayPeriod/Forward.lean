module

public import LeanLibrary.ComplexDynamics.PrimaryRayPeriod.Defs

public section

namespace LeanLibrary.PrimaryRayPeriod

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
open LeanLibrary.BottcherUniqueness
open LeanLibrary.ExteriorStability
open LeanLibrary.CanonicalRays
open LeanLibrary.CompactRayArc
open LeanLibrary.RayBarrier
open LeanLibrary.RepellingBarrier
open LeanLibrary.PeriodicLanding LeanLibrary.RayReturn
open LeanLibrary.RayPersistence
open LeanLibrary.AnalyticLanding
open LeanLibrary.ParabolicRoots LeanLibrary.HyperbolicBoundary
open LeanLibrary.RayExceptions
open LeanLibrary.ConstantPortrait
open LeanLibrary.MilnorUniformization LeanLibrary.HyperbolicComponents
open LeanLibrary.FiniteExceptions
open LeanLibrary.CardioidPortrait
open LeanLibrary.PeriodicDirections
open LeanLibrary.MultipleReturnRoot
open LeanLibrary.ClosedComponents
open LeanLibrary.ParabolicAccess

theorem lands_forward {c u x : ℂ} (hc : c ∈ mandelbrotSet) (hu : ‖u‖ = 1) (hl : landsAt c u x)
    (k : ℕ) (ht : Tendsto (fun t : ℝ => t/2^k) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))) :
    landsAt c (squareIter k u) ((quadraticMap c)^[k] x) := by
  -- BEGIN PROOF
  have h := (chosen_chart hc).toExternalSeries
  have hc' := (continuous_quadraticMap c).iterate k
  change Tendsto (dynRay (seriesAt c) u) (𝓝[>] (0 : ℝ)) (𝓝 x) at hl
  change Tendsto (dynRay (seriesAt c) (squareIter k u)) (𝓝[>] (0 : ℝ))
    (𝓝 ((quadraticMap c)^[k] x))
  refine ((hc'.tendsto x).comp (hl.comp ht)).congr' ?_
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [hpos] with t ht'
  have hpow : 0 < (2 : ℝ)^k := by positivity
  change (quadraticMap c)^[k] (dynRay (seriesAt c) u (t / 2^k)) =
    dynRay (seriesAt c) (squareIter k u) t
  rw [ray_iterate h hu (div_pos ht' hpow) k, mul_div_cancel₀ _ hpow.ne']
  -- END PROOF

end LeanLibrary.PrimaryRayPeriod
