module

public import LeanLibrary.ComplexDynamics.KernelNonvanishing.Defs

public section

namespace LeanLibrary.KernelNonvanishing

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
open LeanLibrary.ClosedRay
open LeanLibrary.RayKernel

theorem value_inner {g : ℂ → ℂ} {c u x : ℂ} (h : RayEnd c g u x) {s : unitInterval}
    (hs : s ≠ 1) (hn : radiusArg u s ≠ 0) :
    radiusArg u s ∈ puncturedBall ∧ closedValue g u x s = externalPoint g (radiusArg u s) ∧
    closedValue g u x s ∈ outside c := by
  -- BEGIN PROOF
  have hz : radiusArg u s ∈ puncturedBall := ⟨radius_inside hs (radius_norm h.unit s), hn⟩
  have he : closedValue g u x s = externalPoint g (radiusArg u s) := by
    rw [closedValue, (numerator_values h).2.2 s hs]
    rfl
  exact ⟨hz, he, he.symm ▸ external_maps h.chart.toExternalSeries hz⟩
  -- END PROOF

end LeanLibrary.KernelNonvanishing
