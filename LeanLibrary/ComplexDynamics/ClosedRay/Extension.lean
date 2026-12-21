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

theorem numerator_extension {c u x : ℂ} {g : ℂ → ℂ} (h : RayEnd c g u x)
    (ha : Continuous (radiusArg u)) (hd : ∀ s : unitInterval, s ≠ 1 → radiusArg u s ∈ unitBall)
    (hl : Tendsto (fun s => g (radiusArg u s)) (𝓝[≠] (1 : unitInterval)) (𝓝 (u*x))) :
    Continuous (closedNumerator g u x) := by
  -- BEGIN PROOF
  classical
  unfold closedNumerator
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases hs : s = 1
  · subst s
    exact continuousAt_update_same.mpr hl
  · apply (continuousAt_update_of_ne hs).mpr
    exact (h.chart.analytic _ (hd s hs)).continuousAt.comp ha.continuousAt
  -- END PROOF

end LeanLibrary.ClosedRay
