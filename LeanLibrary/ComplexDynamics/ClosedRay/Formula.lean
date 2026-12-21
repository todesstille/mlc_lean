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

theorem ray_as_radius (g : ℂ → ℂ) (u : ℂ) {s : unitInterval} (hs : 0 < s.val) (hu : ‖u‖ = 1) :
    g (radiusArg u s) = radiusArg u s * dynRay g u (-Real.log s.val) := by
  -- BEGIN PROOF
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hs0 : (s.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have he : radiusPoint u (-Real.log s.val) = radiusArg u s := by
    rw [radiusPoint, neg_neg, Real.exp_log hs, radiusArg, mul_comm]
  rw [dynRay, he, externalPoint]
  exact (mul_div_cancel₀ _ (mul_ne_zero hs0 hu0)).symm
  -- END PROOF

end LeanLibrary.ClosedRay
