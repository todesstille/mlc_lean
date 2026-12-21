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

theorem numerator_values {c u x : ℂ} {g : ℂ → ℂ} (h : RayEnd c g u x) :
    closedNumerator g u x 0 = 1 ∧ closedNumerator g u x 1 = u*x ∧
    ∀ s : unitInterval, s ≠ 1 → closedNumerator g u x s = g (radiusArg u s) := by
  -- BEGIN PROOF
  refine ⟨?_, Function.update_self _ _ _, fun s hs => Function.update_of_ne hs _ _⟩
  rw [closedNumerator, Function.update_of_ne (show (0 : unitInterval) ≠ 1 from zero_ne_one)]
  change g (((0 : ℝ) : ℂ) * u) = 1
  rw [Complex.ofReal_zero, zero_mul]
  exact h.chart.normalized
  -- END PROOF

end LeanLibrary.ClosedRay
