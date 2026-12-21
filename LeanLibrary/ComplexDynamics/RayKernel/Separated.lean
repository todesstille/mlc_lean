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

theorem radius_distinct {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    {s t : unitInterval} (h : radiusArg v t = radiusArg u s) :
    s = 0 ∧ t = 0 := by
  -- BEGIN PROOF
  have hnorm := congrArg norm h
  rw [radius_norm hv, radius_norm hu] at hnorm
  have ht : t = s := Subtype.ext hnorm
  subst t
  have hs : s.val = 0 := by
    by_contra hs
    have hs0 : (s.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
    exact hne (mul_left_cancel₀ hs0 h).symm
  have hs' : s = 0 := Subtype.ext hs
  exact ⟨hs', hs'⟩
  -- END PROOF

end LeanLibrary.RayKernel
