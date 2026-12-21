module

public import LeanLibrary.ComplexDynamics.ClosedRay.Defs

public section

namespace LeanLibrary.ClosedRay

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
open LeanLibrary.PrimaryRayPeriod

theorem numerator_at_one {g : ℂ → ℂ} {u x : ℂ} (hl : Lands g u x)
    (ht : Tendsto (fun s : unitInterval => -Real.log s.val) (𝓝[≠] (1 : unitInterval)) (𝓝[>] (0 : ℝ)))
    (ha : Continuous (radiusArg u)) (he : radiusArg u 1 = u)
    (hf : ∀ s : unitInterval, 0 < s.val →
      g (radiusArg u s) = radiusArg u s * dynRay g u (-Real.log s.val)) :
    Tendsto (fun s => g (radiusArg u s)) (𝓝[≠] (1 : unitInterval)) (𝓝 (u*x)) := by
  -- BEGIN PROOF
  have hrad : Tendsto (radiusArg u) (𝓝[≠] (1 : unitInterval)) (𝓝 u) := by
    have hlim := ha.tendsto 1
    rw [he] at hlim
    exact hlim.mono_left nhdsWithin_le_nhds
  change Tendsto (dynRay g u) (𝓝[>] (0 : ℝ)) (𝓝 x) at hl
  have hval : Tendsto (fun s : unitInterval => s.val) (𝓝[≠] (1 : unitInterval)) (𝓝 1) :=
    (continuous_subtype_val.tendsto (1 : unitInterval)).mono_left nhdsWithin_le_nhds
  refine (hrad.mul (hl.comp ht)).congr' ?_
  filter_upwards [hval.eventually (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with s hs
  exact (hf s hs).symm
  -- END PROOF

end LeanLibrary.ClosedRay
