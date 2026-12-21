module

public import LeanLibrary.ComplexDynamics.RayKernel.Defs

public section

namespace LeanLibrary.RayKernel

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

theorem kernel_estimate {a b z w : ℂ} {C : ℝ} (hc : 0 ≤ C) (h : ‖b-a‖ ≤ C * ‖w-z‖) :
    ‖diffKernel z w a b - a‖ ≤ ‖z‖ * C := by
  -- BEGIN PROOF
  have he : diffKernel z w a b - a = -(z * ((b - a) / (w - z))) := by
    unfold diffKernel
    ring
  rw [he, norm_neg, norm_mul, norm_div]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg z)
  by_cases hw : w = z
  · simpa [hw] using hc
  · exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hw))).2 h
  -- END PROOF

end LeanLibrary.RayKernel
