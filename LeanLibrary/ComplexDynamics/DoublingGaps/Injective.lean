module

public import LeanLibrary.ComplexDynamics.DoublingGaps.Defs

public section

namespace LeanLibrary.DoublingGaps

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
open LeanLibrary.KernelEdges
open LeanLibrary.RayReciprocity
open LeanLibrary.SemicircleLift

theorem argument_injective {a u v L M : ℂ} (ha : a ≠ 0) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hL : Complex.exp L = a*u) (hM : Complex.exp M = a*v) (he : L.im = M.im) : u = v := by
  -- BEGIN PROOF
  have hnorm (z w : ℂ) (hw : ‖w‖ = 1) (hz : Complex.exp z = a * w) :
      Real.exp z.re = ‖a‖ := by
    rw [← Complex.norm_exp, hz, norm_mul, hw, mul_one]
  have hr := Real.exp_injective ((hnorm L u hu hL).trans (hnorm M v hv hM).symm)
  exact mul_left_cancel₀ ha (hL.symm.trans ((congrArg Complex.exp (Complex.ext hr he)).trans hM))
  -- END PROOF

end LeanLibrary.DoublingGaps
