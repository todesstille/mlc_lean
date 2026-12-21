module

public import LeanLibrary.ComplexDynamics.KernelEdges.Strict
public import LeanLibrary.ComplexDynamics.KernelEdges.Quotient
public import LeanLibrary.ComplexDynamics.KernelEdges.Logarithm
public import LeanLibrary.ComplexDynamics.KernelEdges.Argument
public import LeanLibrary.ComplexDynamics.KernelEdges.Top
public import LeanLibrary.ComplexDynamics.KernelEdges.Right
public import LeanLibrary.ComplexDynamics.KernelEdges.Difference
public import LeanLibrary.ComplexDynamics.KernelEdges.Endpoint

public section
noncomputable section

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

variable {u v : ℂ}

theorem edge_real (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u ≠ v) (s : unitInterval) :
    0 < (edgeFactor u v s).re := by
  obtain ⟨hl,he⟩ := radius_quotient hu hv hn s
  simpa [edgeFactor] using sub_pos.mpr (real_strict hl he)

theorem normalized_edge (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u ≠ v) :
    PathLog (edgeFactor u v) (edgeLog u v) :=
  edge_log_path (edge_real hu hv hn)

theorem angle_gap (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : u ≠ v) :
    |(edgeLog u v 1).im - (edgeLog v u 1).im| < Real.pi :=
  log_difference_bound (edge_argument (edge_real hu hv hn 1))
    (edge_argument (edge_real hv hu hn.symm 1))

end LeanLibrary.KernelEdges
