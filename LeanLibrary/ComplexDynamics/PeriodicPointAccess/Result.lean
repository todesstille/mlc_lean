module

public import LeanLibrary.ComplexDynamics.PeriodicPointAccess.Closed
public import LeanLibrary.ComplexDynamics.PeriodicPointAccess.Compact
public import LeanLibrary.ComplexDynamics.PeriodicPointAccess.Double
public import LeanLibrary.ComplexDynamics.PeriodicPointAccess.Antipodal
public import LeanLibrary.ComplexDynamics.PeriodicPointAccess.Opposite
public import LeanLibrary.ComplexDynamics.PeriodicPointAccess.Free
public import LeanLibrary.ComplexDynamics.PeriodicPointAccess.Boundary

public section
noncomputable section

namespace LeanLibrary.PeriodicPointAccess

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
open LeanLibrary.DoublingGaps
open LeanLibrary.SingleCycle
open LeanLibrary.FixedRayCycle
open LeanLibrary.PrimaryPortrait
open LeanLibrary.CyclicOrder
open LeanLibrary.MonotoneExpansion
open LeanLibrary.OrderedReturn
open LeanLibrary.FullPrimaryPortrait
open LeanLibrary.DiskOmission LeanLibrary.RayTestDisk LeanLibrary.RayOmission LeanLibrary.MultiplierComparison
open LeanLibrary.FundamentalRayArc
open LeanLibrary.ParabolicRayArc
open LeanLibrary.VanishingArgument
open LeanLibrary.RayLogCocycle
open LeanLibrary.ParabolicAngleSum LeanLibrary.PrimaryWake LeanLibrary.RepellingOrbitTips
open LeanLibrary.MovingDiskLog
open LeanLibrary.MovingRayTurn
open LeanLibrary.DistinctLandingDensity
open LeanLibrary.OrbitTurnSum
open LeanLibrary.BlockRotation
open LeanLibrary.TurnSign
open LeanLibrary.ParabolicRayPeriod
open LeanLibrary.ParabolicCriticalOrbit LeanLibrary.ParabolicLanding LeanLibrary.JuliaExpansion
open LeanLibrary.BoundaryParametrization LeanLibrary.SeparatedLanding LeanLibrary.PeriodicFiber LeanLibrary.FixedPointAccess

theorem all_periodic_accesses {g : ℂ → ℂ} {c u x : ℂ} {n : ℕ} (h : ContinuousLanding c g)
    (hc : c ∈ mandelbrotSet) (hz : 0 ∉ juliaBoundary c)
    (hn : 0 < n) (hx : IsPeriodicPt (quadraticMap c) n x) (hu : u ∈ allAccess g x) :
    ∃ k : ℕ, 0 < k ∧ periodicDirection k u := by
  have ha := fiber_no_opposite (n := n) h hz (fun _ _ => opposite_periodic_points hn)
    (fun _ _ _ => opposite_access_end h.chart)
  have he : ∀ v ∈ cycleFiber c g n, ‖v‖ = 1 := by
    rintro v ⟨_,_,hv⟩
    exact hv.1
  obtain ⟨k,hk,hv⟩ := compact_period (closed_fiber_compact h (fiber_preimage h n))
    he ha (fiber_forward h hc) (show u ∈ cycleFiber c g n from ⟨x,hx,hu⟩)
  exact ⟨k,hk,hu.1,hv⟩

end LeanLibrary.PeriodicPointAccess
