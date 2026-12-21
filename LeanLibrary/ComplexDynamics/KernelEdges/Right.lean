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

theorem kernel_right {g : ℂ → ℂ} {c u v x y : ℂ} (h : RayEnd c g u x) (k : RayEnd c g v y)
    (hn : u ≠ v) (t : unitInterval) :
    rayKernel g u v x y (1,t) * edgeFactor v u t = rayDifference g v y x t := by
  -- BEGIN PROOF
  have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [h.unit]; exact one_ne_zero)
  have he : radiusArg v t ≠ u := by
    intro he
    have hr : radiusArg v t = radiusArg u 1 := he.trans (radius_ends u).2.1.symm
    exact one_ne_zero (radius_distinct h.unit k.unit hn hr).1
  change diffKernel (radiusArg u 1) (radiusArg v t)
    (closedNumerator g u x 1) (closedNumerator g v y t) * edgeFactor v u t =
      rayDifference g v y x t
  rw [(radius_ends u).2.1, (numerator_values h).2.1, kernel_formula he]
  unfold edgeFactor rayDifference
  field_simp [hu, sub_ne_zero.mpr he]
  ring
  -- END PROOF

end LeanLibrary.KernelEdges
