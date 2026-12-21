module

public import LeanLibrary.ComplexDynamics.KernelEdges.Defs

public section

namespace LeanLibrary.KernelEdges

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
open LeanLibrary.KernelNonvanishing
open LeanLibrary.SquareLogarithm

theorem kernel_top {g : ℂ → ℂ} {c u v x y : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v y)
    (hn : u ≠ v) (s : unitInterval) :
    rayKernel g u v x y (s,1) * edgeFactor u v s = rayDifference g u x y s := by
  -- BEGIN PROOF
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (by rw [k.unit]; exact one_ne_zero)
  have he : v ≠ radiusArg u s := by
    intro he
    have hr : radiusArg v (1 : unitInterval) = radiusArg u s :=
      (radius_ends v).2.1.trans he
    exact one_ne_zero (radius_distinct h.unit k.unit hn hr).2
  change diffKernel (radiusArg u s) (radiusArg v 1)
    (closedNumerator g u x s) (closedNumerator g v y 1) * edgeFactor u v s =
      rayDifference g u x y s
  rw [(radius_ends v).2.1, (numerator_values k).2.1, kernel_formula he]
  unfold edgeFactor rayDifference
  field_simp [hv, sub_ne_zero.mpr he]
  -- END PROOF

end LeanLibrary.KernelEdges
