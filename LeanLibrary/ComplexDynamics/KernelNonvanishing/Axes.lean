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

theorem ray_axes {g : ℂ → ℂ} {c u v x y : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v y) :
    (∀ t, rayKernel g u v x y (0,t) = 1) ∧ (∀ s, rayKernel g u v x y (s,0) = 1) := by
  -- BEGIN PROOF
  have hleft (t : unitInterval) : rayKernel g u v x y (0, t) = 1 := by
    change diffKernel (radiusArg u 0) (radiusArg v t)
      (closedNumerator g u x 0) (closedNumerator g v y t) = 1
    rw [(radius_ends u).1, (numerator_values h).1]
    exact (kernel_axes 0 _ 1 _).1
  refine ⟨hleft, ?_⟩
  intro s
  by_cases hs : s = 0
  · subst s
    exact hleft 0
  · have hz : radiusArg u s ≠ 0 := by
      intro he
      apply hs
      apply Subtype.ext
      change s.val = (0 : ℝ)
      simpa only [he, norm_zero] using (radius_norm h.unit s).symm
    change diffKernel (radiusArg u s) (radiusArg v 0)
      (closedNumerator g u x s) (closedNumerator g v y 0) = 1
    rw [(radius_ends v).1, (numerator_values k).1]
    exact (kernel_axes _ 0 _ 1).2 hz
  -- END PROOF

end LeanLibrary.KernelNonvanishing
