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

theorem edge_log_path {u v : ℂ} (hp : ∀ s, 0 < (edgeFactor u v s).re) :
    PathLog (edgeFactor u v) (edgeLog u v) := by
  -- BEGIN PROOF
  have hc : Continuous (edgeFactor u v) :=
    continuous_const.sub ((radius_ends u).2.2.div_const v)
  have hs (s : unitInterval) : edgeFactor u v s ∈ slitPlane :=
    mem_slitPlane_iff.mpr (Or.inl (hp s))
  refine ⟨continuous_iff_continuousAt.mpr ?_, ?_, fun s => Complex.exp_log (slitPlane_ne_zero (hs s))⟩
  · intro s
    exact (continuousAt_clog (hs s)).comp hc.continuousAt
  · simp [edgeLog, edgeFactor, (radius_ends u).1]
  -- END PROOF

end LeanLibrary.KernelEdges
